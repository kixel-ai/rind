# Load experiment

The Zen 4 pilot timed four operations on a Ryzen 7 255 desktop running Linux with the performance governor. Each cell summarizes five paired rounds at revision `d3e9615a0d8e3822f56b7fbe61970b0fc6df1689`, alternating the order of load levels between rounds. Criterion warmed up for one second and measured for three. The benchmark ran on logical CPU 5. Each synthetic worker occupied one logical CPU. CPU 13, the benchmark's SMT sibling, was varied independently of the 14 other logical CPUs. [Reported measurements](https://github.com/steelhead99x/rind/pull/235#issuecomment-7028844246)

In [zen4.csv](zen4.csv), ratios divide rind time by competitor time, so smaller favors rind. The clock is the measured frequency of CPU 5. The source reports medians and observed extrema to three decimal places. It supplies only medians for idle, hence the empty range fields. The experiment had no unprivileged access to the package energy counter.

With only the SMT sibling busy, AES-128-GCM's median moved from 0.908 to 0.860, an absolute difference of 0.048. All five loaded rounds fell between 0.858 and 0.862. A tight spread can therefore coexist with a shift larger than 2%. With every other CPU and the sibling busy, SHA-256's median stayed near idle (0.992 versus 0.994), but individual rounds fell on both sides of 1 (0.957 to 1.005).

Keep shared-load timings diagnostic until a second host class and a real CI or agent workload have been measured against quiet runs. Testing an adaptive acceptance rule also needs the round-level pairs, an independent quiet rerun, and the cost of replaying the same background workload under both strategies. The pilot's extrema cannot establish a bootstrap interval or a false-rejection rate.
