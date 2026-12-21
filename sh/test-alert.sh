#!/usr/bin/env bash
# Exercise sh/alert.sh's T3 ack validation and Discord fallback with a stub curl.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir "$tmp/bin"
cat >"$tmp/bin/curl" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail

url="${!#}"
printf '%s\n' "$url" >>"$FAKE_CURL_LOG"

if [[ "$url" == "$ALERT_T3_URL" ]]; then
    has_proto=0
    has_max_redirs=0
    has_write_out=0
    has_header_stdin=0
    prev=''
    for arg in "$@"; do
        case "$prev" in
            --proto) [[ "$arg" == "=https" ]] && has_proto=1 ;;
            --max-redirs) [[ "$arg" == "0" ]] && has_max_redirs=1 ;;
            -w) [[ "$arg" == '\n%{http_code}' ]] && has_write_out=1 ;;
            -H) [[ "$arg" == "@-" ]] && has_header_stdin=1 ;;
        esac
        if [[ "$arg" == *"$ALERT_TOKEN"* ]]; then
            echo "fake-curl: token leaked into argv" >&2
            exit 99
        fi
        prev=$arg
    done
    if (( !has_proto || !has_max_redirs || !has_write_out || !has_header_stdin )); then
        echo "fake-curl: missing expected T3 curl flags: $*" >&2
        exit 98
    fi
    header=$(cat)
    if [[ "$header" != "Authorization: Bearer $ALERT_TOKEN" ]]; then
        echo "fake-curl: unexpected auth header on stdin" >&2
        exit 97
    fi
    if [[ "${FAKE_T3_EXIT:-0}" != "0" ]]; then
        exit "$FAKE_T3_EXIT"
    fi
    printf '%s\n%s' "${FAKE_T3_BODY:-}" "${FAKE_T3_STATUS:-500}"
    exit 0
fi

if [[ "$url" == "$DISCORD_WEBHOOK" ]]; then
    exit 0
fi

echo "fake-curl: unexpected URL $url" >&2
exit 96
EOF
chmod +x "$tmp/bin/curl"

t3_url="https://t3.example.test/alerts"
discord_url="https://discord.example.test/webhook"
secret_token="secret-alert-token-never-log"

run_case() {
    local name=$1 expect_discord=$2 t3_status=$3 t3_body=$4 t3_exit=${5:-0} expect_reason=${6:-}
    local log="$tmp/calls.log"
    local out="$tmp/output.log"
    : >"$log"

    if ! PATH="$tmp/bin:$PATH" \
        FAKE_CURL_LOG="$log" \
        FAKE_T3_STATUS="$t3_status" \
        FAKE_T3_BODY="$t3_body" \
        FAKE_T3_EXIT="$t3_exit" \
        ALERT_T3_URL="$t3_url" \
        ALERT_TOKEN="$secret_token" \
        DISCORD_WEBHOOK="$discord_url" \
        GITHUB_ACTIONS="" \
        RUN_REPO="kixel-ai/rind" \
        RUN_NAME="Check" \
        RUN_CONCLUSION="failure" \
        RUN_URL="https://github.com/kixel-ai/rind/actions/runs/1" \
        RUN_TITLE="test subject" \
        RUN_REF="main" \
        RUN_EVENT="schedule" \
        RUN_ACTOR="bot" \
        bash "$root/sh/alert.sh" discord >"$out" 2>&1; then
        echo "FAIL ($name): sh/alert.sh exited nonzero:" >&2
        cat "$out" >&2
        exit 1
    fi

    local t3_calls discord_calls total_calls
    t3_calls=$(grep -cxF "$t3_url" "$log" || true)
    discord_calls=$(grep -cxF "$discord_url" "$log" || true)
    total_calls=$(wc -l <"$log" | tr -d ' ')

    if (( t3_calls != 1 )); then
        echo "FAIL ($name): expected 1 T3 call, got $t3_calls (log: $(cat "$log"))" >&2
        exit 1
    fi
    if (( discord_calls != expect_discord )); then
        echo "FAIL ($name): expected $expect_discord Discord call(s), got $discord_calls" >&2
        cat "$out" >&2
        exit 1
    fi
    if (( total_calls != 1 + expect_discord )); then
        echo "FAIL ($name): expected $((1 + expect_discord)) total curl calls, got $total_calls" >&2
        exit 1
    fi
    local out_text
    out_text=$(cat "$out")
    if [[ "$out_text" == *"$secret_token"* ]]; then
        echo "FAIL ($name): ALERT_TOKEN leaked in output" >&2
        exit 1
    fi
    if [[ -n "$t3_body" && "$out_text" == *"$t3_body"* ]]; then
        echo "FAIL ($name): response body leaked in output" >&2
        exit 1
    fi
    if [[ -n "$expect_reason" && "$out_text" != *"$expect_reason"* ]]; then
        echo "FAIL ($name): expected '$expect_reason' in output, got: $out_text" >&2
        exit 1
    fi
}

valid_ack='{"action":"started","threadId":"thread-123"}'

# Valid 200 and 201 acks (with or without trailing newline) suppress Discord fallback.
run_case "200-valid-ack" 0 200 '{"action":"commented","threadId":"thread-200"}'
run_case "201-valid-ack" 0 201 "$valid_ack"
run_case "201-valid-ack-trailing-newline" 0 201 "${valid_ack}"$'\n'

# 202 falls back even with a valid ack body.
run_case "202-with-ack" 1 202 "$valid_ack" 0 "HTTP 202"

# 200 with invalid/missing/empty ack falls back once without leaking body.
run_case "200-html" 1 200 '<html><body>Sign in</body></html>' 0 "HTTP 200 invalid ack"
run_case "200-non-json" 1 200 'ok-not-json-body' 0 "HTTP 200 invalid ack"
run_case "200-empty-body" 1 200 '' 0 "HTTP 200 invalid ack"
run_case "200-missing-thread-id" 1 200 '{"action":"started"}' 0 "HTTP 200 invalid ack"
run_case "200-empty-thread-id" 1 200 '{"action":"started","threadId":""}' 0 "HTTP 200 invalid ack"
run_case "200-non-string-action" 1 200 '{"action":1,"threadId":"thread-1"}' 0 "HTTP 200 invalid ack"
run_case "200-json-array" 1 200 '[]' 0 "HTTP 200 invalid ack"
run_case "200-multi-json" 1 200 '{} {"action":"started","threadId":"thread-1"}' 0 "HTTP 200 invalid ack"

# Redirect, rate-limit, health-gate, and transport errors each fall back once.
run_case "302-redirect" 1 302 "$valid_ack" 0 "HTTP 302"
run_case "429-rate-limit" 1 429 '{"error":"rate limited"}' 0 "HTTP 429"
run_case "503-unhealthy" 1 503 '{"error":"unhealthy"}' 0 "HTTP 503"
run_case "transport-error" 1 000 '' 28 "curl exit 28"

# Unset ALERT_TOKEN skips T3 and delivers directly to Discord.
: >"$tmp/calls.log"
PATH="$tmp/bin:$PATH" \
    FAKE_CURL_LOG="$tmp/calls.log" \
    ALERT_T3_URL="$t3_url" \
    ALERT_TOKEN="" \
    DISCORD_WEBHOOK="$discord_url" \
    RUN_REPO="kixel-ai/rind" \
    RUN_NAME="Check" \
    RUN_CONCLUSION="failure" \
    RUN_URL="https://github.com/kixel-ai/rind/actions/runs/1" \
    RUN_TITLE="test subject" \
    RUN_REF="main" \
    RUN_EVENT="schedule" \
    RUN_ACTOR="bot" \
    bash "$root/sh/alert.sh" discord >"$tmp/output.log" 2>&1
if [[ "$(cat "$tmp/calls.log")" != "$discord_url" ]]; then
    echo "FAIL (unset-token): expected only Discord call, got: $(cat "$tmp/calls.log")" >&2
    exit 1
fi
