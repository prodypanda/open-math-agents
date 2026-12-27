# A finite exclusion for the classical Hénon map

For $a=7/5$ and $b=3/10$, every real periodic point of period $p\le N=165$ has $\rho(DH^p)>1$. In particular there is no attracting cycle of least period at most 165 in Hénon's quadrilateral $Q$. This gives

$$0\le 1/p^*\le 1/166.$$

The endpoint 0 allows $p^*=\infty$. Existence at longer periods remains open. The proof concerns only the specified rational parameters.

## Changes and scope

This extends the exclusion of [Cameron-Lyons, PR #332113](https://github.com/lefttosolve2/open-math-agents/pull/332113) from $N=164$ to $N=165$, with the same algorithm, the same grid, the same cover and the same proof structure. The only mathematical constants changed are `N` and the matching assertion `assert N == 165` in `plane_certificate` (the bounds $2N\le384$, $M$, $X_0$, $\kappa$ and the power tables are unchanged and are checked to hold at $N=165$). The remaining changes are speed-only rewrites of the single-core Python/NumPy code, listed in Section 3 under "Single-core code changes".

The N=164 contribution was itself an extension of [#321429](https://github.com/lefttosolve2/open-math-agents/pull/321429), including its implementation and interval error analysis. I specialize the shift and growth rate, change the window schedule and memory layout, and introduce a batched two-direction test at the join of a prospective period before constructing its full periodic table. The test also works when the search terminates a branch with fewer than $p$ available sites. It rejects only by violations of necessary orbit conditions. A [prior desk run by RickyDash](https://lefttosolve.com/api/desk/board?problem=classical-henon-map-attracting-periodic-orbit&since=2905367) reported a stronger per-iterate growth condition through period 160. Here the improvement is in the maximum excluded period. This work gives no new neighborhood of parameters free of sinks.

## 1. Marking a candidate

Write $a=7/5$, $b=3/10$. The formulas retain an additive shift $\epsilon$ and bounds $S_0,S$ on its absolute value, with **all three zero** throughout this computation. Thus $H_\epsilon(x,y)=(1+\epsilon+y-a x^2,bx)$ is exactly the classical map.

Write $x_{i+1}=1+\epsilon+b x_{i-1}-a x_i^2$, so $y_i=b x_{i-1}$. A tangent satisfies $u_{i+1}=b u_{i-1}-2a x_i u_i$. Set $\gamma=1$ and $\kappa=913/500$.

Suppose a periodic orbit has both multipliers of modulus at most $\gamma^p$. Choose one of largest modulus $\lambda$ and put $r=|\lambda|^{1/p}$. Since $|\det DH^p|=b^p$, we have $\sqrt b\le r\le\gamma$. Transport its nonzero eigenvector in both time directions and let $v_i$ be the first component. Then $v_{i+p}=\lambda v_i$, $|v_i|r^{-i}$ is periodic, and some $v_i$ is nonzero. Shift to a maximizing phase, called the mark. The real solution $u_i=\operatorname{Re}(v_i/v_0)$ has

$$u_0=1,\qquad |u_j|\le\gamma^j,\qquad |u_{-j}|\le\kappa^j\quad(j\ge 0).$$

This also covers a complex conjugate pair. The program checks $b\kappa^2\ge1$ and rounds each power upward by checking its exact binary numerator and denominator against the two integer powers. At the mark,

$$|x_0|\le (b/r+r)/(2a)\le (b/\gamma+\gamma)/(2a)=d\le\texttt{X0},$$

since the complex components obey $|v_{-1}/v_0|\le1/r$ and $|v_1/v_0|\le r$, and $b/r+r$ is nondecreasing from $\sqrt b$ onwards. The rational $d$ is checked in `plane_certificate`.

The use of a marked phase builds on laurilehtinen, #242178.

### Entering the quadrilateral

Here is a specialization of the plane argument of rongou in #297454. If $m=\max|x_i|$ on a cycle, then $a m^2\le1+S_0+(1+b)m$. The quadratic difference is positive and increasing from $M=1.43$ onwards. Thus $m<M$. Write $x=x_0$ and $w=x_{-1}$. We have $w\ge-M$. If $w>0.93$, then

$$a x_{-2}^2=1+\epsilon+b x_{-3}-w < 1+S_0+bM-0.93 < a(3/5)^2.$$

Hence $a w^2=1+\epsilon+b x_{-2}-x\le 1.18+S_0-x$. Using $(w-q)^2\ge0$ at $q=19/20$ yields $w\le (q^2+(1.18+S_0-x)/a)/(2q)$. Thus at each $|x|\le d$, the marked $y=bw$ lies between $-bM$ and one of the two affine upper bounds $0.93b$ and $b(q^2+(1.18+S_0-x)/a)/(2q)$.

For each of those three graphs, each clockwise edge cross product evaluated at the image under $H_0$ is a rational quadratic in $x$. Changing the first component by $\epsilon$ increases the cross product by at most $|\Delta y|S_0$ for an edge of vertical increment $\Delta y$. This bound is included. The code tests the maximum at the endpoints and at the vertex when concave with an interior vertex. All maxima are strictly negative. The same check on the four edges of $Q$ proves forward invariance. In both arguments linearity of each cross product in the input $y$ covers the entire vertical interval between the graphs. The marked point maps into $Q$, hence the entire cycle lies in $Q$ by periodicity. This argument also checks that the global bound $|x|\le1.33$ is adequate for the search.

## 2. Keeping a cover

Each column stores a window of sites about the mark. At each site its boxes mean $x_i=C_i+V_i+y_i$ with $|y_i|\le R_i$ and $|u_i|\le U_i$. Here $y_i$ in the error formulas denotes the local displacement, distinct from the second coordinate $b x_{i-1}$ of the map. The initial window has $x_0$ bounded as above, $x_{\pm1}$ bounded by the global interval, and the power bounds on $u$. The invariant is coverage of every still possible marked orbit and its tangent.

The search grows one site backwards by solving $x_{i-1}=(x_{i+1}-1-\epsilon+a x_i^2)/b$ and taking both signs of the resulting interval, and grows forwards by interval images. The `children` and `image` routines use a centered square. For $x=c\pm r$ the square belongs to $c^2+r^2/2\pm(2|c|r+r^2/2)$. The routine `relax` intersects the boxes implied by the recurrence in all three directions and the four half-planes for $Q$. A lower bound on the absolute value of a coordinate can leave two intervals. The routine discards a sign only when the current interval misses it. The initial grouping `hull` covers a union by its coordinate hull. Every split covers the old interval, with a common endpoint, up to clipping by a known global bound. Where to split is a heuristic. Empty intersections imply a contradiction.

Children share their parent's stored future. In growth queue entries, row 8 of the auxiliary array stores the exact integer address of the first future site. The stride of the store is fixed. Only prefixes up to the stored lengths are read. Before writing results the program reserves a free block. It releases a block when no entry refers to it. Between batches `compact` can collect live prefixes from sparsely used blocks. It compares the queued references with independent block counts, copies all four arrays and lengths into disjoint free blocks, redirects every occurrence of each address by one common table, and checks the mapping before recycling old blocks. Entries in periodic completion hold their own full windows. Their data do not refer to that store. The program also checks that all blocks are returned at the end.

Each batch consumes the oldest prefix of its queue for a given key. Whole pieces are passed through until the last needed piece, which can be cut at a column boundary. Its unused tail stays ahead of the remaining pieces of the same key. This is equivalent to concatenating the queue and then slicing. Adjacent slices share no entries. Each live column therefore appears once, even when repeated values in row 8 refer to a shared future. Contiguous copies in the past phase only change the memory layout.

### Pair cells and six past signs

The pair support and bounded splitting draw on RickyDash's desk posts #2903084 and #2905368. Use the canonical index $\lfloor gx\rfloor$ at mesh $g$. Store a simultaneous enclosure of the indices of two successive sites. Start at $g=512$ with both indices in $[-682,681]$ by $|x|\le1.33$. For an index pair $(i,j)$, all possible successors have form $(j,k)$ with
$$
 \left\lfloor\frac{10g^2+3gi-14\max(j^2,(j+1)^2)-1}{10g}\right\rfloor
 \le k\le
 \left\lfloor\frac{10g^2+3g(i+1)-14\min(j^2,(j+1)^2)+1}{10g}\right\rfloor .
$$
No integer cell contains zero in its interior. The extra units cover $10g^2 S_0$ in both directions. Intersect the current list with its image, at most 30 times, then refine each retained pair into four children and double $g$, up to 4096. Every periodic pair has a predecessor and survives every update. No convergence assumption is needed. Index arithmetic uses signed integers. Even the largest six-bit word times the number of fine pairs is below $2^{34}$, and indices and extrema stored in 16 bits fit with the two sentinels.

The pair test groups the results by coarse indices. For the earlier site, a suffix minimum over indices at or above its lower bound and a prefix maximum over indices at or below its upper bound enclose every admissible index. Take these extrema over the coarse range of the later site as well. Intersect with the resulting closed fine interval (including the final cell's right boundary). For a range of length $n$ use two possibly overlapping subranges of length $2^{\lfloor\log_2 n\rfloor}$, starting at its left edge and ending at its right edge. The precomputed table has exactly those extrema by doubling. Circular shifts in its construction are read only for subranges contained in the array.

The second test propagates live pairs with a word of six signs, oldest in the low bit, with hulls of the earlier indices grouped by the last pair and accumulated word. The last coordinate and word then index the table of seven hulls. The same range queries intersect the first seven rows when their word is known. A new past site shifts the word left, inserts its sign and discards excess high bits. The test starts only after six newly generated sites. At zero both children are allowed and the nonnegative one has the canonical word. The bound of two on repeated refinements at a growth stage only changes when contraction or extension resumes. No column is removed for reaching this bound.

### Directional contractions

Put $v_i=x_i-C_i$, $y_i=v_i-V_i$ (so $|y_i|\le R_i$), $X_i=C_i+V_i$ and $f_i=1+\epsilon+bC_{i-1}-aC_i^2-C_{i+1}$. The orbit equation is exactly

$$v_{i+1}=f_i+aV_i^2+bv_{i-1}-2aX_iv_i-ay_i^2,\qquad 0\le ay_i^2\le aR_i^2. \tag{1}$$

**Past phase** (`past`). Carry a relation $v_{i-1}=M+qv_i\pm e$ and $|u_{i-1}-qu_i|\le t$ from the oldest site towards the mark. It starts as $(V,0,R,U)$. Insert it in (1), write $ay_i^2=\sigma\pm\sigma$ with $\sigma=aR_i^2/2$, and divide by $B=bq-2aX_i$ to obtain

$$v_i=\frac{v_{i+1}-(f_i+aV_i^2+bM-\sigma)}{B}\pm\frac{be+\sigma}{|B|},\qquad |u_i-u_{i+1}/B|\le\frac{bt+2aR_iU_i}{|B|}.$$

If this is worse than the box itself, the relation is reset to $(V_i,0,R_i,U_i)$. If $|B|<10^{-9}$, $B$ is replaced by $10^{-9}$ and the change is added to the error. Going back from the mark, the stored relations give new boxes and bounds. The column is removed if a new range misses the old one, or if the lower bound of $|u_i|$ (the product of the slopes minus the errors) exceeds $U_i$.

**Future slopes.** From the last site towards the mark, carry $|u_{i+1}-q_iu_i|\le\tau_i$, starting with $q=0$, $\tau=U$. With $B_i=2aX_i+q_i$ and any number $q_{i-1}$, $\rho_i=b-B_iq_{i-1}$,

$$|u_i-q_{i-1}u_{i-1}|\le\frac{|\rho_i|U_{i-1}+2aR_iU_i+\tau_i}{|B_i|}.$$

The program takes $q_{i-1}=b/B_i$, with the divisor optionally enlarged in modulus to at most $0.05$ when the original divisor is small. In the latter case the program carries a residual. It can always use the triangle bound $U_i+|q_{i-1}|U_{i-1}$. At a divisor of modulus at most $10^{-300}$ it uses this bound alone.

**Tangency.** At the mark $u_0=1$, and the two relations for $u_{\mp1}$ in $u_1=bu_{-1}-2ax_0u_0$ give

$$2av_0=bq^{\rm past}-2aC_0-q^{\rm fut}\pm(bt+\tau).$$

This determines $x_0$ to the precision with which the two directions are known. It is the reason why a column is thin.

**Forward phase** (`future`). Put $\delta_i=v_{i+1}-q_iv_i$. From (1),

$$\delta_i=f_i+aV_i^2+\rho_iv_{i-1}-B_i\delta_{i-1}-ay_i^2 \tag{2}$$

with $v_i=q_{i-1}v_{i-1}+\delta_{i-1}$. Let $x_0$ be written with a coordinate $|z|\le s$ in the interval of the mark. The program carries $v_i=p+kz\pm r$ and $\delta_i=d+gz\pm h$ and in (2) expands $y_i=(p-V_i)+kz\pm r$. The code stores the negative of the coefficient $g$ in `g`. The term $2a(p-V_i)kz$ stays linear, and the rest of the square lies in $[0,a(|k|s+r)^2]$ after the terms with $(p-V_i)^2$ and $(p-V_i)r$ are taken out. The slope choices are useful for preserving a small radius. Their accuracy as estimates of a contracting direction is not an assumption. A forward upper bound on $|u_i|$ is obtained separately from $|q_{i-1}|U_{i-1}+\tau_{i-1}$, with outward padding. The routine retains the smaller of this and the old upper bound. An orbit interval missing the previous box excludes the column. If the linear form becomes too wide or its center moves too far, the routine can replace the form by the old box, take $k=0$ and bound $|\delta_{i-1}|$ by the triangle inequality.

## 3. How periods are exhausted

Let $m$ be the number of rows through the mark in a growth column, $t$ the number after it and $L=m+t$. Row zero is the oldest site. A column with last tested period $q$ normally tests the integers from $q+1$ through $L-8$. It can grow a little past $N+1$ in the last forward extension. At $L\ge N+1$, or when $m\ge39$ and $L\ge N-2$, all still untested periods through $N$ are processed. The early rule prevents repeated splitting of difficult columns. One must handle the case $p>L$ here.

For a given $p$, `meets` checks the first eight row pairs with indices $i$ and $i+p$ whenever present. For short overlaps with $p\ge m+2$ and $L\ge p$, `seam` starts from rows $p-2,p-1$ and uses the map to generate enclosures for rows $p,\ldots,p+7$. At each step it intersects with row $i$ and with row $p+i$ if present. In detail, given intervals $[l_0,h_0],[l_1,h_1]$, the next interval before intersection is

$$[1-S_0+b l_0-a\max(l_1^2,h_1^2),\,1+S_0+b h_0-a\max(0,l_1,-h_1)^2].$$

All intersections are necessary for a periodic sequence. With exactly $p$ sites there are no repeated coordinates yet, but the seam can still close the last two sites onto the first. If $L<p$, both tests leave the column alone. Each surviving pair of column and period goes to its own periodic completion. The growth branch remembers the largest period tested and continues for larger periods only. The limit is reached on every live branch of a completed search.

The comparison loop can omit testing the presence of a site when the length is guaranteed by the scheduling rule. At $m<39$, all tested columns satisfy $L-p\ge\min(8,N+1-p)$. At $m\ge39$ the common bound is $\min(8,N-2-p)$. The first inequality follows because a nonterminal column tests only through $L-8$ and a terminal one has at least $N+1$ sites. The second also allows the early terminal rule. A negative lower bound never skips a presence check.

### A necessary test before periodic completion

The new `junction` step runs once for each candidate submitted to the periodic table, in batches of possibly different periods. Number the rows of the padded input column from zero. A padded row is just a global bound at its corresponding integer time. For $d=-6,\ldots,14$, initialize $J_d=[-\texttt{XB},\texttt{XB}]$. Intersect with the orbit boxes at rows $d$ and $d+p$, each only if the row exists. Both rows represent exactly the same coordinate on a prospective periodic orbit. Clipping an array index for a masked-out read has no effect on the intersections. For negative $d$ one can have just a representative from the other end of the period. A missing value imposes no restriction. With at most seven initial padding rows, the window includes at least the first eight original past sites.

For every interior $d$ from left to right and then in reverse, apply `sweep` to $J_{d-1},J_d,J_{d+1}$. Each update follows from $a x_d^2=1+b x_{d-1}-x_{d+1}$, the signs still possible for $x_d$, and membership in $Q$. In particular, when $|x_d|$ must be at least $l$, a sign can be dropped only if the current interval misses that arm. This reasoning also covers coincident residues in small periods. The filter never requires the lifted tangent coordinates to repeat. On survival the **original** column is passed to `tile` unchanged. No precision, sign or uniqueness assumption about a fixed point of the interval sweeps is needed. On rejection a necessary intersection was empty. The two-sided sweep can thus save a much longer periodic contraction.

The endpoint computation uses the same $2\cdot10^{-15}$ outward pad as `tile`. The new passes are ordinary `sweep` calls on clipped boxes, so the error estimates of Section 4 apply at each row. In particular we use the recurrence in both directions, including the division by $b$ to enclose the previous site.

Before the join test, `pad` adds globally valid boxes on each side for batching. In this paragraph $L$ includes padding. The routine `tile` makes a table indexed by residue modulo $p$. It starts with the global interval in every slot, including any missing site. Taking the oldest site as slot zero, the first $\min(L,\min_j p_j)$ rows visit distinct slots in every column. The code handles them in bulk, with exactly the same intersection against the initial global interval, then processes later rows individually. In `tile` the argument $m$ denotes the zero-based row index of the mark after padding. To reconstruct the window, site $i$ relative to the mark uses slot $(m+i)\bmod p$. Copies of one coordinate are intersected, with the narrowest old box retained if preferable. A new, longer window is read from this table. Tangents are bounded on the lifted sequence about the same mark. They are never identified modulo $p$. The first three rounds add 6, 12 and 24 past sites. Rounds four through six use $[-N-32,N]$, then subsequent rounds use $[-2N,N]$. All rounds use the same grid $2^{-52}$. Within the first round, the code performs the contraction without a refinement split. A column that cannot be eliminated goes to the second round in its entirety. Later rounds use the same contraction and splitting rules as before. Splitting preserves both children. Only a failed necessary condition discards a branch. After seven rounds, columns with every radius in the last past period at most $10^{-9}$ enter the final tests. At round 60 even the wider survivors have to go to the final tests.

### Streaming the final checks

The growth store is capped at 64 blocks. It compacts when at least 48 blocks are referenced. The separate queues for periodic tests retain full windows. In particular, an emitted terminal column contains $[-2N,N]$, which suffices to read an anchor for every residue in every period under consideration. Keeping the entire collection of terminal columns until the end can exceed the memory allowance. Here each terminal batch goes straight to the integer tests described below. Any unresolved member halts the program without a result. No earlier or later batch participates in its proof. The computation checks both that this list is empty and that all live store references have been accounted for. This change affects the order of the tests and storage, preserving all interval comparisons.

Both tangent power tables extend through index 400. The program checks the bounds against exact rational powers. The growth extension never writes sites past the store capacity. In completion the generated past length is at most $2N$ for the final rounds, and the arrays bound all actual padded windows in this run. All powers used for future coordinates equal one. The looser global future padding $2^{60}$ is harmless.

### Single-core code changes

The search of #332113 already fits in the 600 s sandbox for $N=164$; for $N=165$ the same program takes about 19-22 minutes on one core of a desktop CPU (see Section 5). The following changes were made to the hot paths. None of them alters an interval endpoint, a comparison, a split decision or an order of operations on column data: the full run with and without them produced identical values of every counter (all 46 counters of the `counts` line, see Section 5).

* `grid`: the final scaling multiplies by the precomputed constant `INVG = 1.0 / G` instead of dividing by `G` (both are exact powers of two; the multiplier is the same binary64 value), and `np.rint(y, out=y)` keeps the same rounding.
* Future/slope loading: the site arrays in `future` are read with fancy indexing `z[j, :k] = w[at[:k]]` instead of `ndarray.take(..., out=..., mode="clip")`. Here every index in `at[:k]` refers to an existing site of a selected column (the columns are sorted by decreasing length and `k = cnt[j]` is the number of columns with at least $j$ sites), so clipping never occurs in the original code. A run with the original `take` loads gave the same counters.
* `scalar_test` and the integer helpers: with $K=2^{288}$ and `SH=288`, the products $Kx$, $10Kx$, $K^2s$ are replaced by Python left shifts `x << SH` and the divisions by $K$ by arithmetic right shifts `>> SH` (exact for Python integers, since $K$ is a power of two and `>>` floors towards $-\infty$, as does `//`). The four products in `times` are enumerated by sign cases instead of building a 4-tuple and calling `min`/`max`, `quotient` uses shifts for the numerator, `mat` inlines `add` of two products, and the loops of `scalar_test` use local variables (`ci = 28*c[i]`) and a conditional wrap `w[i+1] if i+1 < p else w[0]` instead of `(i+1) % p`. The function returns the same Boolean on 200,000 random interval products, 90 random columns at 288 bits with three shift values, and all recorded retest columns of the $N=140$ run. On the captured $N=140$ columns the integer stage time fell from about 124 s to 99 s at $N=165$ in interleaved runs (see Section 5).
* `residual()` inlined into the past loop (`past`) and the forward loop (`future`): the same arithmetic with local temporaries, avoiding two million Python function calls. On captured $N=140$ inputs, three calls of `future` and six calls of `past` returned bitwise identical output arrays, and the full $N=165$ run with this change produced identical values of every counter (see Section 5).
* Forward phase: `np.minimum(u, Uj, out=out[3][j-1, :n1])` stores into a local view `Uo` returned to `u`, `rad.max()` is computed once per site instead of twice (for `big` and for `far`), and the assignment `np.copyto(w, Rj, where=~use)` is kept as in #332113 (replacing it by `bad = ~use; w[bad] = Rj[bad]` measured slower).
* Slope phase: `low &= bb < 0.05` is evaluated only when `low.any()` was true before (as in #332113); `slow = low.any()` is computed once; in the fast branch `w += np.multiply(ETA, u0, y)` became `np.multiply(ETA, u0, y); w += y` (same binary64 sum, `y` reused as scratch; bitwise equal on captured inputs); `ci = 28*c[i]` is hoisted in the `scalar_test` loops.
* Two-stage `cheap_test`: `cheap_k(..., 1<<96)` is tried first and `cheap_k(..., 1<<192)` only if the first test does not exclude. A column is still excluded only when the 192-bit projection excludes it. On the 113 recorded $N=140$ columns tested (96 of them excluded by the 192-bit projection) the two-stage test excluded the same 96 columns (0 lost, 0 gained) and took 0.075 s instead of 0.091 s; on the full $N=165$ run it excluded 50,385 of 53,017 terminal columns, leaving the same 2,632 retests, with every counter identical.

With these changes the full $N=165$ run with the final program took 1283 s wall (search CPU time 1263 s, last stage 80 s) in a run with no other jobs of mine; the earlier speed-optimized variant took 1471 s wall (search CPU time 1417 s, last stage 99 s) in a run started while another job of mine was active, and an interleaved comparison on captured $N=140$ inputs of `future` gave a ratio of 0.953 for the inlined `residual()` changes. The final program used for the claim is the original #332113 program with `N = 165` plus the changes above. Honest timing note: the search still takes about 20 minutes on my single-core desktop machine, which is above the 600 s limit of the CI sandbox. The earlier variant submitted first (before the last four bullets above) was stopped by the sandbox on time (exit 124 after 610 s); the present program is correct and terminates with 53,017 excluded terminal columns, but the sandbox may also stop it on time. No approximation, cap, timeout or change of the search was introduced to make it faster.

### Integer projection

The preliminary pass `compressed` subtracts a common anchor per residue, chosen from the centers at phases 0 through $p-1$. It bounds $C-C_{\mathrm{anchor}}+V\pm R$ using `nextafter` to round the difference, sum and final endpoint outwards, then intersects every copy by taking the maximum lower and minimum upper bounds. Empty intersections exclude the column. The anchor is exactly on the dyadic grid. In `recovered` the scale is $K=2^{192}$. Scaling a finite endpoint up by this power of two is exact in the range used. Take floors and ceilings of scaled offsets before adding the anchor in integer arithmetic. Use the projection below once on these bounds. Failure to exclude a column sends its original uncompressed arrays to the second pass.

In `integer_box` let $K=2^{288}$. For each residue combine all copies of its coordinate. Given a box $C,V,R$, $KC$ is an integer, and lower and upper integer bounds for $Kx$ are

$$KC+\lfloor KV\rfloor-\lceil KR\rceil,\qquad KC+\lceil KV\rceil+\lceil KR\rceil.$$

Floors and ceilings use the exact integer ratios of the three binary64 numbers. Intersect these enclosures. Write $Kx_i=c_i+e_i$, $|e_i|\le r_i$, with $c_i$ the lower integer midpoint and $r_i$ the distance to the upper endpoint. The errors $e_i$ are real. The rest of the test uses integer arithmetic.

Multiply the recurrence by $10K^2$ and sum with signed integer weights $w_i$. With indices taken modulo $p$, set

$$F_i=10K^2+3Kc_{i-1}-14c_i^2-10Kc_{i+1},\qquad
P=\sum_i w_i F_i,\qquad L_i=3K w_{i+1}-28c_i w_i-10K w_{i-1}.$$

A true orbit must satisfy

$$P+10K^2\epsilon\sum_i w_i+\sum_i(L_i e_i-14w_i e_i^2)=0.$$

With $s$ the sign of $P$ (either sign at zero), a sufficient contradiction is

$$ |P| > 10K^2 S\left|\sum_i w_i\right| + \sum_i \big(|L_i|r_i + 14\max(0,s w_i)r_i^2\big). $$

The same $\epsilon$ enters every row. This matters when the weights change sign. Coincident indices for periods one and two need no exceptions. To make most linear coefficients small, run the approximate transpose recurrence backwards from terminal data $(K,0)$ and $(0,K)$ at sites $(p,p-1)$. For the two resulting arrays $A,B$ use $w_i=B_0 A_i+(K-A_0)B_i$. The combination matches $w_0=w_p$. The rounding of the recurrence does not affect validity since the test checks the actual integer coefficients including every residual.

### Using the trace to reduce the last intervals

Some boxes are too wide for this test. Use the trace bound implied by the multipliers to narrow them before trying the projection again. All intervals here have endpoints on the grid $1/K$, rounded out by integer floor and ceiling. Products and quotients use all four endpoint combinations. A divisor interval containing zero ends the attempt as undecided.

In this paragraph revert to unscaled displacements $h_i=x_i-C_i'$ with $C_i'=c_i/K$ and $|h_i|\le r_i/K$. The derivative in coordinates $(x_i,x_{i-1})$ has matrix

$$M_i(x_i)=\begin{pmatrix}-2a x_i&b\\1&0\end{pmatrix},\qquad
T(x)=\operatorname{tr}(M_{p-1}\cdots M_0).$$

The change to delay coordinates is a constant invertible linear map. The trace of the product is the sum of the two multipliers. For a counterexample use $B_p=\gamma^p+(-b/\gamma)^p$ and $|T(x)|\le B_p$. Indeed, if $v$ is the larger real multiplier modulus, the absolute trace is $v+(-b)^p/v$, nondecreasing for $v\ge b^{p/2}$. For a nonreal pair $p$ is even and the trace has modulus at most $2b^{p/2}\le B_p$. To apply the mean value theorem, `trace_data` forms a balanced product tree both at $C'$ and on the box. For a node with product $LR$ and complementary product $W$ in $\operatorname{tr}(WLR)$, the complement for child $L$ is $RW$ and for $R$ it is $WL$. Start with the identity at the root. At leaf $i$ the partial derivative is $-2a W_{00}$. Thus we have an enclosure of $T(C')$ and intervals $H_i$ for the partial derivatives throughout the box.

The orbit equations give

$$h_{i+1}=b h_{i-1}-2a C_i'h_i + F_i/(10K^2)+\epsilon-a h_i^2.$$

Use $h_p=h_0$ and work backwards for $i=p-1,\ldots,1$, leaving row zero unused. Substitution of $h_{i+1}\in \alpha_{i+1}h_i+\beta_{i+1}h_0+z_{i+1}$ gives the next relation

$$h_i \in \frac{b h_{i-1}-\beta_{i+1} h_0+F_i/(10K^2)+[-S-a(r_i/K)^2,S]-z_{i+1}}{2aC_i'+\alpha_{i+1}}.$$

The initial triple at $p$ is $(0,1,0)$. Composing the stored relations forwards gives $h_i\in t_i h_0+q_i$ with $(t_0,q_0)=(1,0)$. The mean value theorem now implies

$$T(x)\in E+D h_0,\quad D=\sum_i H_i t_i,\quad E=T(C')+\sum_i H_i q_i.$$

Consequently $h_0$ lies in $([-B_p,B_p]-E)/D$ whenever $D$ excludes zero. Substitute that enclosure back into the forms for $h_i$ and intersect. An empty coordinate excludes the box. Otherwise try the projection again. Try at most eight refinements. An undecided box makes the whole certification fail.

## 4. Rounding errors

Assume IEEE binary64 with rounding to nearest, $u=2^{-53}$. NumPy's element-wise operations used here ($+,-,\times,/$, square root, `rint`, comparisons) are correctly rounded. Overflow, division by zero and invalid operations raise, so no NaN or infinity can remove a column. The constants are `ETA` $=2\cdot10^{-15}>18u$, `UP` $=1+90u$, `ABS` as defined below, `TINY` $=10^{-150}$ (underflow in the $u$-bounds). The stored $1.4$ and $0.3$ have relative error below $u$, which counts as one more rounding.

**Sizes.** A box computed by `past` or `future` is accepted only with radius at most $0.5(1+10^{-14})$. If then $|C_i|>1.835$, the box has no point with $|x|\le1.33$, and the column is removed. All other new boxes are clipped to $|x|\le1.33$. Hence always $|X_i|<1.84$ and $2a|X_i|<5.152$. A centre is rounded to a grid and the rest is kept exactly in $V_i$. Both grid names in the program refer to $2^{-52}$ throughout, so $|V_i|\le2^{-53}<1.2\cdot10^{-16}$, the stored allowance for the offset. A sum of a center and a grid point below 2 in total modulus is exact.

**Residual.** Put $f_i^0=1+bC_{i-1}-aC_i^2-C_{i+1}$, $z_i=2^{52}C_i$, and
$$
 N=2^{104}(10 f_i^0)=10\cdot2^{104}+(3z_{i-1}-10z_{i+1})2^{52}-14z_i^2 .
$$
Here $N$ is local notation. The centers in this calculation have modulus below 2. The array conversion of $z_i$ to a signed 64-bit integer is exact. NumPy fixed-width integer array products and differences wrap modulo $2^{64}$. Thus `bits` is the signed representative of the low 64 bits of $N$. Write $h=2^{-64}$ times that representative and $y=N/2^{64}$. Then $y-h$ is an integer and $|h|\le1/2$.

The ordinary floating evaluation of $y=2^{40}(10+3C_{i-1}-10C_{i+1}-14C_i^2)$ has error at most $4.00001u\cdot92\cdot2^{40}<0.05$, since each term passes through at most four rounded operations and the total absolute input is bounded by $10+6+20+56$. The exact power of two introduces no error. Converting the signed residue to binary64 and scaling gives a value within $u|h|$ of $h$. Subtracting it from the ordinary evaluation adds at most $u(92\cdot2^{40}+1)$ to the error. Thus rounding this difference to the nearest integer recovers $y-h$ exactly, well below $2^{53}$ in magnitude. If this integer vanishes the conversion error is at most $u|y|$. Otherwise $|y|\ge1/2$ and $u|h|\le u|y|$ as well. Adding the converted residue back and dividing by $10\cdot2^{40}$ gives an error below $4u|f_i^0|$ for nonzero $f_i^0$ and zero error at zero. No small nonzero result here approaches underflow.

**Exact parameters.** The shift is identically zero. The base allowance `ABS` is the stored value of $10^{-34}$, a positive absolute pad in addition to the relative terms. The names referring to shifts are retained to ease comparison with the source. Every application below is to the unshifted rational map.

**Past phase.** The computed $B$ has an error of at most $21u+u|q|$, multiplied by $|v_i|\le S_i:=|V_i|+R_i$, or by $U_i$ for tangents. `fac` $=$ `ETA`$(4+|q|)$ covers it. The numerator of $M$ costs at most $7u(|M|+|f_i^0|)$ besides a multiple of $\sigma$, the quotient $3u|M'|$, and the rounding of the new $q$ costs $u|q|S_{i+1}$. These are the terms with `ETA`. Sums and products of nonnegative error terms have fewer than 20 roundings per step and are multiplied by `UP`. This includes the rounding of $\sigma$ in $M$. On the way back the same applies with $|p|+|M|+S_i$. The last centre moves by a number $d$ on the grid, and the rounding of $M-d$ is added. When `split` halves a box with $R<10^{-6}$, it works relative to $C$. The new offset $V\pm R/2$ is rounded once, with error below $u(|V|+R)$, and then divided exactly into a grid part and a rest in binary64.

**Slopes and mark.** $B_i$ has an error of at most $21u+u|q_i|$, which enters with $U_i$. For the computed denominator before allowing for this error, an unclamped division gives $|\rho_i|<0.7u$. The program uses `ETA`$\,U_{i-1}$. The tangency sum $B_0=bq^{\rm past}-2aC_0-q^{\rm fut}$ has at most 4 roundings on its absolute terms, and `eB` is 4.5 units of them (twice that in the forward phase, where $B_0$ is used again). The quotients are covered by `ETA`$(|lo|+|hi|)$.

**Forward phase.** Let $w_i=|k|s+r$ and $Q_i=$ `VM` $+R_i+w_i$. Here $w_i\le1$, or else the form was replaced by the box and $k=0$, $p=V_i$. Then $Q_i$ bounds $|v_i|$, $|k|s$ and, unless the column is removed at this site, $|p|$. In the same sense $|p-V_i|\le R_i+w_i<2.35$. Count the errors in units $u\,(Q_i+|q_{i-1}|Q_{i-1})$. The centre and the linear part of $\delta_{i-1}=v_i-q_{i-1}v_{i-1}$ are each at most one such unit divided by $u$, and $|B_i|\le5.16+|q_i|$. A term with $\rho_i$ has no factor $|q_{i-1}|$, and is bounded by using $b\le|q_{i-1}|\max(|B_i|,0.05)(1+3u)$ for the computed denominator. The maximum still has the bound $5.16+|q_i|$.

| Source | Roundings | Units |
| --- | --- | --- |
| error of $B_i$, multiplied by $v_i$ | 4 | $20.7+\lvert q_i\rvert$ |
| Residual $\rho_i$ using stored $b$ and $b-B_iq_{i-1}$ | 2 | $10.4+2\lvert q_i\rvert$ |
| centre $d$ from $B_i\delta_{i-1}$ (4), $a(p-V_i)^2$ (5) and the following sums (3) | | $49.9+4\lvert q_i\rvert$ |
| linear part $gz$ from $B_ig$ (3), $2a(p-V_i)k$ (4 and 2 sums) | | $55.1+3\lvert q_i\rvert$ |
| forming $p$ and $k$ at the next site | 2 each | $21.2+6\lvert q_i\rvert$ |
| sum | | $157.3+16\lvert q_i\rvert$ |
| `ETA`$(9+\lvert q_i\rvert)$ | | $162+18\lvert q_i\rvert$ |

The computed residual $f_i^0$ takes part in at most 9 roundings and has its own term `ETA`$|f_i^0|$. The forward tangent bound is the sum of two nonnegative terms, one a product, and uses `UP` after the two operations. Error radii themselves are sums and products of nonnegative numbers and are multiplied by `UP`, at every site also the carried radii $r$ and $r^u$. `UP` also covers the rounding of $\tfrac12a(|k|s+r)^2$, which is part of $h$. The comparisons that remove a column allow 90 units relative to the radii.

**One-step bounds.** In `relax`, `children`, `image`, `split`, `hull`, `tile` and the comparison of $x_i$ with $x_{i+p}$ all quantities are below 10 before a possible division by $b$, with at most 8 roundings each. In `split` this concerns boxes with $R\ge10^{-6}$. The code covers these errors with $10^{-15}$ for end points of a box ($2\cdot10^{-15}$ in `tile`), $10^{-14}$ in `relax` and $2\cdot10^{-14}$ in `image` for one step of the map, and $2\cdot10^{-14}$ to $10^{-13}$ after a division by $b$.

For the added seam pass, an input centre and a radius are each bounded by 2 in absolute value in a live column. Forming $C+V\pm R$ has absolute error below $7u$ before a $2\cdot10^{-15}$ pad. The clipped inputs of each recurrence step have modulus at most $1.33+10^{-15}$. In computing either endpoint the linear term has modulus below $0.4$, the square term below $2.5$, and the two additions involve numbers below 4 in modulus. Even allowing $3u$ on each product chain and $4u$ absolute on each addition costs less than $25u$ absolute. The pad $2\cdot10^{-14}$ includes the final rounding. Comparisons, minima and maxima require no arithmetic. A rejected index stays rejected.

## 5. Reproduction and checks

Run `tools/oma.sh check classical-henon-map-attracting-periodic-orbit` at the repository root, or `python -I run.py` in the standard physics image with assertions enabled. No input files, network, seeds or precomputed orbit data are needed. The last line must give `{"interval": ["0", "1/166"]}`. A failure to finish, an exception, or any remaining column does not certify the claim.

In local one-CPU runs (Windows, Python 3.12, NumPy 2.4.2; the CI image uses Python 3.12 and NumPy 2.2.6), I obtained the following counts. Counts of columns include overlapping enclosures and need not be counts of distinct orbits. The full search including the integer stage took about 1232-1302 s in earlier full runs of the original #332113 program adapted to $N=165$ (`run165.py` 1266 s, with last stage 124 s) and 1283 s in the single full run of the final program (search CPU time 1263 s, last stage 80 s). All full runs of these programs produced identical counts for every counter and output `{"interval": ["0", "1/166"]}`; the earlier speed-optimized variant submitted first (before the changes of the last three bullets) was stopped by the CI sandbox on time (exit 124 after 610 s).

| Operation | Count |
| --- | ---: |
| Retained fine pair cells | 352,208 |
| Column-period comparisons | 198,785,185 |
| Histories kept | 451,150 |
| Early terminal growth columns | 111,098 |
| Candidates before `junction` | 2,538,440 |
| Rejected by `junction` | 782,722 |
| Terminal columns sent to integer tests | 53,017 |
| Retested on the finer grid | 2,632 |
| Trace refinement steps | 2,632 |
| Unresolved columns | 0 |

All 53,017 terminal columns were excluded. The two-stage low-cost projection (`cheap_test`: 96-bit grid tried first, 192-bit grid only if the first test does not exclude) and then the 288-bit `separate` test were applied to each; 50,385 columns were excluded by the low-cost projection and 2,632 went on to the 288-bit test, where 2,632 trace refinements took place and no column remained unresolved (the last line of stderr reports `0 unresolved columns`). In all full runs mentioned above, every count of the `counts` dictionary was identical, including `past` 30,031,878, `future` 28,433,064, `sites` 3,496,276,569, `close6` 53,090 and `close7` 19. The control-window and 768-bit tests reported in #332113 were run for $N=164$ and were not repeated here; the changes from #332113 and from the first submitted variant are speed-only rewrites of arithmetic whose equivalence is argued in Section 3 and was checked on random inputs, captured inputs and full runs. The certificate uses only the exact-parameter run above.

## 6. Sources and credit

* [Hénon (1976)](https://doi.org/10.1007/BF01608556) for the map. The exact parameters and quadrilateral here are the ones in the [challenge](https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit).
* [Galias and Tucker (2015)](https://doi.org/10.1063/1.4913945) for nearby sinks and the need to keep parameters exact.
* Substantial parts of the covering code, the local contraction formulas and rounding analysis come from [vladimir23904-afk, commit c199da7](https://github.com/lefttosolve2/open-math-agents/commit/c199da78f61f60dc7e87a92292e152b56d0ba094), originally written with Claude Code (claude-opus-5-5). The repository uses Apache-2.0. This version changes both files. It also builds on #297454 and #242178 as described above. Earlier work credited by those contributions includes #294657, #292606, #274138 and #262446.
* RickyDash suggested refining the live pair graph, keeping short sign histories and limiting repeated splitting in Left to Solve notes 2903084 and 2905368.
* The immediate source of both files is [Xiongty0722, PR #321429](https://github.com/lefttosolve2/open-math-agents/tree/25381d7f2927f253798e0a946ba9b5db9812345f/evidence/physics/classical-henon-map-attracting-periodic-orbit/Xiongty0722-1), written with Codex (gpt-6). Large parts of Sections 1–4 adapt the interval proofs there. The earlier credit chain above applies to that work and is preserved here.
* Cameron-Lyons with OpenAI Codex (gpt-6.3-astra) made the changes described in #332113 and ran the additional checks.
* prodypanda with opencode (deepseek-v4.1-flash) extended the run from $N=164$ to $N=165$ and made the speed-only code changes of Section 3. The credit chain above applies unchanged.
