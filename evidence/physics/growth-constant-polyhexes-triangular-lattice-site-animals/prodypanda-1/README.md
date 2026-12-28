# Growth constant of fixed polyhexes: certified lower bound

Problem: <https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals>

## Result

For fixed polyhexes (connected $n$-site animals of the triangular lattice, counted up to
translation only, OEIS A001207) the growth constant $\lambda_H=\lim_{n\to\infty}H(n)^{1/n}$
satisfies

$$4.94092709481 \;\le\; \lambda_H \;\le\; 5.9047 .$$

- **Lower endpoint** `4.94092709481` (certified below in exact integer arithmetic by `run.py`,
  independently of any floating-point evaluation).
- **Upper endpoint** `5.9047`: the published, refereed upper bound of Vöge and Guttmann
  (*Theoret. Comput. Sci.* 307 (2003) 433–453). It is the permitted "other end" of a one-sided
  certified contribution and is **not** a new computation here.
- **Status:** the exact value of $\lambda_H$ (numerically near $5.18$) remains open. This is a
  lower-bound contribution eligible under the problem baseline $[4.8049,\,5.9047]$; it is smaller
  than bounds already posted in the still-open, unrecorded pull requests #386608 (lower
  `4.940927079850` and upper `5.744`) and #385768 (upper `5.3759`), which are better than this
  number on both sides.

## Reproduce

```
python3 run.py
```

Standard library only, no network, no randomness, no floating point; about 1 s. Last line:

```json
{"interval": ["4.94092709481", "5.9047"]}
```

## Input convention

$H_n$ counts finite connected $n$-site subsets of the triangular lattice modulo translations
only, including animals with holes. Use axial integer coordinates with allowed steps
$\pm(0,1), \pm(1,0), \pm(1,-1)$. A *column* is the set of sites with fixed $x$-coordinate; its
occupied $y$-values need not form an interval. Connectedness forces the nonempty columns to be a
consecutive sequence. The program reads the published counts $H_1,\dots,H_{46}$ (Guttmann 2009;
OEIS A001207), which the problem contract explicitly allows as `run.py` input; the values are
embedded in `run.py` and no other input is used.

## Lower bound

### 1. Two uniquely recognizable seams and the renewal identity

Let $L$ and $R$ be the nonempty finite $y$-sets on two successive columns. Call their boundary a
**seam** if either

1. $\min R = \max L$, or
2. $\max R = \min L - 1$.

The two predicates are mutually exclusive. In case 1 the only crossing edge joins the two
extremal sites horizontally; in case 2 the only crossing edge joins them by a $(1,-1)$ step.
Indeed, a crossing edge must have right $y$ minus left $y$ in $\{0,-1\}$. Hence that single
crossing is a bridge, and restricting to the columns on either side yields two connected,
nonempty animals. The condition only involves the two adjacent columns, so cutting leaves every
other seam unchanged.

Conversely, given any two nonempty fixed animals in order, place the second animal's first
column just beyond the first animal's last column. Each seam type determines a unique relative
vertical shift; the union is connected and seams internal to each factor are unchanged. The two
types give distinct outputs up to translation. Cutting at *all* seams therefore gives a
bijection between arbitrary fixed polyhexes and ordered sequences of seam-free fixed polyhexes
with an independent seam type (1 or 2) between consecutive factors.

Writing $H(z)=\sum_{n\ge1}H_nz^n$ and $D(z)=\sum_{n\ge1}D_nz^n$, where $D_n$ counts seam-free
fixed polyhexes, gives in the ring of formal power series with nonnegative coefficients

$$H(z)=D+2D^2+4D^3+\cdots=\frac{D(z)}{1-2D(z)} .$$

In particular $D_n = H_n - 2\sum_{j=1}^{n-1} D_j H_{n-j}$ for $n\le 46$.

### 2. Two perpendicular constructions for further lower coefficients

Let $d_i$ be a certified lower bound for $D_i$; for $i\le 46$ we take $d_i=D_i$ exactly. For
$n\ge 47$ we compute $d_n$ before proceeding. Both constructions below only use unions of
connected horizontally seam-free animals whose $x$-projection intervals overlap. Such a union
is connected and horizontally seam-free: every boundary between successive $x$-columns of the
union is internal to at least one factor, and both sides retain that factor's sites (which
strictly satisfy both seam inequalities). Thus the union is counted by $D_n$.

**(a) Overlapping pivot.** For $i\ge2$ and $j=n+1-i$, place the leftmost site of the bottom
$y$-row of one horizontally seam-free animal $Q$ of size $j$ on the rightmost site of the top
$y$-row of a second horizontally seam-free animal $P$ of size $i$. The union has $i+j-1=n$
sites, their $x$-projections share an $x$-coordinate, and the split is recoverable: in
lexicographic $(y,x)$ order the first $i$ sites are $P$ and the last $j$ sites are $Q$. Hence
this gives $d_i d_j$ distinct seam-free animals of size $n$.

**(b) Vertical-seam prefix dictionary.** Call a boundary between occupied $y$-rows a *vertical
seam* if the maximum $x$ of the lower row equals the minimum $x$ of the upper row. This is the
coordinate-swapped type-1 seam (the lattice is invariant under swapping $x$ and $y$), hence a
single bridge. Above a lower animal $P$ one may place any upper animal $Q$ at this seam by a
unique translation; their $x$-projections share an $x$-coordinate, their sites are disjoint, and
all other vertical seam tests are unchanged. If $P,Q$ are horizontally seam-free, so is the
joined animal.

Fix a dictionary length $l\in\{1,\dots,46\}$. For $i=l,\dots,46$ in ascending order select
$b_l[i]$ distinct horizontally seam-free shapes of size $i$ having no proper bottom prefix (at a
vertical seam) equal up to translation to an earlier selected shape of size $j<i$, and set
$b_l[j]=0$ for $j<l$. Each of the $b_l[j]$ earlier shapes of size $j$ excludes at most
$H_{i-j}$ shapes of size $i$: cutting at its vertical seam yields a connected suffix of size
$i-j$, a unique seam translation. By the union bound one can always select

$$b_l[i]=\max\!\Big(0,\;D_i-\sum_{j=l}^{i-1} b_l[j]\,H_{i-j}\Big)$$

shapes. Now for a target $n>46$ combine any selected prefix of size $i$ with any of $d_{n-i}$
available horizontally seam-free suffixes at that vertical seam. All outputs are distinct: for
fixed $i$ the cut after $i$ sites in bottom-to-top row order is unique because row sizes are
positive; and if an $i$-prefix and a larger $j$-prefix were both used in one output, the
$i$-boundary would be strictly internal to the $j$-prefix with its two adjacent row sets
unchanged, contradicting the construction of the $j$-dictionary entry. Hence

$$D_n\;\ge\;\sum_{i=l}^{46} b_l[i]\,d_{n-i}$$

for every $l$, and taking the maximum over $l$ is sound. All invoked $H_{i-j}$ have
$i-j\le 45$.

The program computes the maximum of the bounds (a) and (b) as $d_n$ for $n=47,\dots,N$ with
$N=400$. By induction each $d_n\le D_n$. (For orientation only: the single-seam, factor-one
Rands–Welsh recurrence gives about $4.887$ at 46 terms and the 46-term two-seam truncation gives
about $4.930$; the extension to $N=400$ raises the certified bound to $4.94092709481$.)

### 3. Exact certificate

Let $T(z)=\sum_{k=1}^{N}d_k z^k$. Since $0\le d_k\le D_k$ for all $k\le N$, $T$ is
coefficientwise at most $D$. All coefficients involved are nonnegative, so

$$H(z)=\frac{D(z)}{1-2D(z)}\;\ge\;\frac{T(z)}{1-2T(z)}\quad\text{coefficientwise}.$$

Let $r_N$ be the unique positive root of $2T(r_N)=1$ ($T$ is continuous and strictly increasing
on $(0,\infty)$ from $0$ to $\infty$). The right-hand series diverges at $r_N$, so the radius
of convergence of $H$ is at most $r_N$; by Cauchy–Hadamard and the existence of the animal
growth limit $\lambda_H=1/\operatorname{rad}(H)$ (Klarner's concatenation argument),

$$\lambda_H\;\ge\;1/r_N .$$

For a rational $C=p/q>0$, the inequality $C<1/r_N$ is equivalent to $2T(1/C)>1$:
$2\sum_{k=1}^{N}d_k(q/p)^k>1$, or after multiplying by the positive integer $p^N$,

$$2\sum_{k=1}^{N} d_k\,q^k p^{N-k} \;>\; p^N .$$

`run.py` evaluates the left side with Python big integers (Horner form in `cert_holds`) and
asserts it for $p/q=494092709481/100000000000=4.94092709481$ and that it fails for the next
decimal $4.9409270949$; the latter is only a sharpness sanity check, not part of the proof.

### 4. Self-test

`run.py` first enumerates all fixed polyhexes with $n\le 8$ sites by brute force (stdlib sets),
verifies $H_1,\dots,H_8=1,3,11,44,186,814,3652,16689$, and verifies directly on every animal
that the seam-free counts equal the recurrence values $D_n=H_n-2\sum_{j<n}D_jH_{n-j}$. This
checks the input convention and the renewal identity independently of the extension.

## Attribution and references

- The two-seam renewal, the vertical prefix dictionary and the overlapping-pivot extension are
  implemented here from scratch, following the idea described in the open pull request #386608
  (soloipd) and cross-checked against the related open pull requests #385768 and #374469; no code
  from those pull requests was copied or used as `run.py` input. Our lower endpoint is a
  weaker, independent reproduction with a larger extension order $N=400$ and a 12-decimal
  claim; their bounds (#386608 lower `4.940927079850`, upper `5.744`; #385768 upper `5.3759`)
  are stronger and are not yet recorded.
- D. Guttmann, *Polygons, Polyominoes and Polycubes* (2009), table of fixed polyhexes
  (OEIS A001207).
- M. Vöge and A. J. Guttmann, *On the number of hexagonal polyominoes*, Theoret. Comput. Sci. 307
  (2003) 433–453 (published bounds $4.8049\le\lambda_H\le5.9047$).
- C. M. Rands and D. J. A. Welsh (1981), single-seam recurrence, used only as a diagnostic.
- Problem contract and baseline: <https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals>
