# Supplementary code and certificates

The reference implementation verifies the bounds in Table 1 of the [free-order paper](../../../Free-order.pdf), with its own diagnostic numerical margins. The separate implementation checks the same three inequalities with different numerical margins. The first encloses the root. The other two certify strict inequalities on entire parameter regions. In the notation of the paper, the speeds are positive and sum to one, $d=\max_i\alpha_i$, $q=\sum_i\alpha_i^2$ and $v=q-d^2$.

## 1. Reference verification

Run these commands from this directory. Python 3.9 or later with its standard library suffices. The checks were run with Python 3.12.16.

```sh
python3 verify.py --workers 4
```

The default is one worker. Only the rectangle checks are parallelized. Both modes print the same [expected output](expected.txt). To run the checks without starting child processes, run the three scripts below separately and omit the worker count on the last command.

| Command | Paper | What is checked |
| --- | --- | --- |
| `python3 root.py` | Equation (6), Sections 2.4 and A.1 | Two one-sided quadratures and the scalar estimates for $d\ge0.802$ |
| `python3 small.py` | Proposition 4, equations (11)–(16) and A.2 | The weighted excess divided by $q$ for $0<q\le0.01$ |
| `python3 large.py 4` | Proposition 6, Lemma 7 and A.3–A.5 | The absolute weighted excess for $q\ge0.01$, $d\le0.802$ |

All three scripts use integers of unbounded precision. The first two also use rational arithmetic. Every number in the log that is expressed in units of $10^{-k}$ must be multiplied by $10^{-k}$. Scaled integer division uses a floor or a ceiling, with the sign of the numerator taken into account. The proof of the error bounds appears in the appendix.

### Reading the checks

1. In [root.py](root.py), `density` computes a one-sided value of the transformed integrand. The trapezoidal upper bound on $J(0.74544032)$ is $0.999999977472$. The midpoint lower bound on $J(0.74544034)$ is $1.000000015076$. The strict increase of $J$ then brackets its root.
2. In [small.py](small.py), `aggregate` computes the array of prefix losses for the bin endpoints. The same row maximum is used for the positive aggregate term and the loss. The array of upper bounds on $T$ is passed to `envelope`, which computes bounds on $W$ at the integration nodes. The function `integrals` bounds the two integrals by chords. The largest upper bound in (11) is $-0.00056097642482787684$, below $-10^{-4}$. Its bin begins at $0.005908203125$. The unbounded bin is checked separately.
3. In [large.py](large.py), `parse` checks each record and `check_cover` verifies (32) using unions of closed intervals. For each record, `polygon` constructs an upper polygon for (25). The function `check_row` checks concavity and the tangent cost constraint, evaluates (33) and (30), and uses the larger of the two corrections in (27) when it is positive. For every starting node it also considers the tail bound. Its right-to-left recurrence computes the same maximum over partitions as (28). The largest upper bound on (31) is $-0.000004001549$, below $-4\cdot10^{-6}$.

The last two numbers have different normalizations. Section 6 uses the strict bounds in Propositions 4 and 6 to control the largest load.

## 2. The witness data

[boxes.txt](boxes.txt) has 2,014 lines without a header. Each line has space-separated integers in the following order.

| Fields | Count | Meaning |
| --- | ---: | --- |
| `d0 d1 v0 v1` | 4 | Closed rectangle endpoints |
| `B c` | 2 | The constants in the tangent inequality |
| `p N` | 2 | Number of initial cells and number of tangent abscissas |
| `z` | $N$ | Tangent abscissas for the common prefix bound |
| `x` | 17 | Additional endpoints on the flat part of the polygon |
| `y` | $p+N+17$ | Value of the tangent parameter on each successive cell |

The counts `p N` are ordinary integers. Divide every other field by one million. For Figure 4, [cover-rectangles.tex](../../../latex/free-order/cover-rectangles.tex) lists the first four fields at that scale, as the corners $(d_0,v_0)$ and $(d_1,v_1)$. All checks read the original integers in [boxes.txt](boxes.txt).

The code recomputes the polygon, its slopes, the function $Y$, the integrals, the error bounds and the partition maximum. No objective values are read from the file. The witnesses were found by numerical optimization. The supplied witnesses and verification code establish feasibility and the required bounds independently of the exploratory optimization scripts, which are not part of the archive.

The reference check covers 182 strips. The largest grid has 264 cells. In total, the recurrence evaluates 13,834,730 pairs of distinct grid endpoints. To inspect the record with the largest upper bound, run

```sh
python3 large.py --row 182
```

The [diagnostic output](row182.txt) reports the lower bound on $\tau$ and upper bounds on $K_1$, $D_m$ and (31). Each is rounded separately to twelve decimal places after the full calculation. Recombining rounded intermediate values can change the last digits. Single-record mode skips coverage and the other objective checks.

## 3. Separate implementation

Run the following from this directory using a POSIX shell, Python 3 and a C++17 compiler with signed 128-bit integers and the undefined-behavior sanitizer. GCC 14.2.0 was used for the supplied [output](alternate/expected.txt). The `CXX` environment variable can select another compatible compiler.

```sh
sh alternate/verify.sh
```

The script compiles with assertions and the sanitizer enabled in a temporary subdirectory of `alternate` and removes the binaries on exit. It needs write access there. Both implementations use the same witness file and mathematical reductions. They implement the enclosures separately.

- [check_root.py](alternate/check_root.py) integrates in $r$ on $[0,22]$. With $p(r)=P_g(t_0(r))$, one has $p\le3$, $|p'|\le9/\mathrm e<4$ and $|p''|\le54/\mathrm e^2+9<17$. Thus $|(\mathrm e^{-r}p)''|\le28\mathrm e^{-r}$. With $h=2^{-14}$, the composite midpoint error is at most $28h^3/[24(1-\mathrm e^{-h})]\le28h^2(1+h)/24$. The omitted tail is at most $3\mathrm e^{-22}$. Outward Taylor bounds of degree seven and six enclose the exponential factors.
- [check_small.cpp](alternate/check_small.cpp) uses scale $10^{13}$, $r,z$ spacing $1/500$ up to 14, and the wider bracket $[0.7453,0.7456]$. The degree-three and degree-four Taylor bounds for $\exp(-1/500)$ are propagated by multiplication. The loss bins have width $1/2000$ up to $4/5$. The implementation constructs the upper hull of lines in $u$ by cross products. It integrates using 4,000 uniform intervals, the left endpoint for the decreasing numerator and the right endpoint for the increasing reciprocal. Its normalized upper bound is $-0.0009625614008$.
- [polygon.hpp](alternate/polygon.hpp) uses scale $10^{14}$ for vertices and $10^{18}$ for line coefficients. It evaluates the reduced exponential at $\ell/(64z)$ using degrees 17 and 18 followed by six squarings. A padding of $10^{-14}$ in each intercept permits a different rounding of the last intersection. Direct checks at both ends certify that each segment is above its assigned unpadded line.
- [check_large.cpp](alternate/check_large.cpp) builds outward intervals for each term at scale $10^{14}$. Its logarithm table uses spacing $10^{-4}$ and 1,200 terms, with five terms for the residual of at most $1/600$. The two tail bounds are checked by `check_root.py`. This version evaluates (28) from left to right and checks the cover in file order. Its absolute upper bound is $-0.00000400139911$.

The two implementations need only certify the same strict inequalities. Different grids and error estimates account for the different numerical margins.
