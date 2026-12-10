# m1: PQ proofs, velocity follow-ups, and release readiness

## Goal

Give TLS 1.3's post-quantum operations (ML-KEM and one-shot ML-DSA) and X-Wing
their strict ✓, publish the CNSA 2.0 announcement, land the scheduled
post-merge CI/cache measurements and externally blocked release-runner legs
moved out of m0, and run the repository's recurring audits.

## Plan

- MoQ coverage finished when MoQ switched in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250) (Bun was dropped on 2026-11-11).
- Post-quantum proofs and announcement moved here in Dec 2026: [tls-pq-proofs](/quest/m1/tls-pq-proofs/README.md) (maintainer, 2026-12-07), [xwing-tiers](/quest/m1/xwing-tiers.md), and [cnsa2-announce](/quest/m1/cnsa2-announce.md) (maintainer, 2026-12-06). [cfrg-hybrids](/quest/m3/cfrg-hybrids.md) moved to m3 on 2026-12-10 while waiting on the IRTF CFRG RFC Editor queue.
- Rescoped 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ renamed from "MoQ coverage"; scheduled measurements ([ci-speed](/quest/m1/ci-speed.md), [queue-warm-measure](/quest/m1/queue-warm-measure.md), [queue-mbx-remote-cache](/quest/m1/queue-mbx-remote-cache.md)) and externally blocked release-runner quests ([release-aarch32-pi](/quest/m1/release-aarch32-pi.md), [release-s390x-ibm](/quest/m1/release-s390x-ibm.md), [release-checks-speed](/quest/m1/release-checks-speed.md)) moved here from m0; and the eight `audit-*.md` quests switched from `Required: /quest/m0/README.md` to staggered `Scheduled` dates so audits are not frozen behind m0's external waits.
