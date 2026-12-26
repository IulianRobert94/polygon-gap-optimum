# The optimum in a regular-polygon model for gaps between cube-full and powerful integers

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · [GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

OpenAI Codex assisted as a research, proof and implementation tool. [Sources and scope](PRIORITY.md).

## 1. Statement

We optimize the isolated local readings of [J, §§4–6]. We vary the rational cover, the number of marked points, their distribution between the two fibres, the order profile and all the individual weights. We retain the canonical cyclotomic charges specified below. The answer is

$$
 \rho=3-\sqrt{40-72\sqrt{3/11}},\qquad
 \boxed{\beta=\frac{46}{\rho}=31.7010423472\ldots}.
$$

The theorem is unconditional **about this model**. It uses no spectral height inequality. Interpreting $\beta$ as an upper-bound exponent in a Diophantine inequality requires separate arithmetic and spectral arguments. The proof makes no assertion about the existence of solutions to [Erdős #366](https://www.erdosproblems.com/366).

### Covers

Take a degree-$D$ complex rational function with all branch values in $\{0,1,\infty\}$. Points over zero have local degree $1$ or $3$, and points over one have local degree $1$ or $2$. There are $q\ge1$ distinct poles. Mark $r\ge3$ simple points whose union is a Möbius image of the $r$-th roots of unity. Write $h$ for the number of marks over one. There are also $a$ unmarked simple points over zero and $b$ over one. By Riemann–Hurwitz,

$$
 2D-2=\frac{2(D-r+h-a)}3+\frac{D-h-b}2+D-q,\qquad
 D+12+h=4r+4a+3b+6q.                                      \tag{1}
$$

Use type A for a mark over zero and type B for one over one. Their coefficient parameters $d$ are $2/3$ and $1/2$, respectively. They correspond to the smallest good-prime valuations, three on the cube-full side and two on the powerful side, in the isolated estimate.

### Charges

The charge at a mark is $\gamma$ per unit of weight. To avoid a normalization ambiguity we specify $C=\exp(4\gamma)$. Set $H=2^{\varphi(r)}$. Use the following canonical schedule, allowing either assignment of the two charges to equally sized groups. The latter freedom enlarges the model. The schedule follows the flag constants of [F, §2.2] with $\gamma=\log E$, keeping the two halves separate instead of using the worse charge on both. For odd $r$ it is the half-root convention.

| Condition | $C$ |
|---|---|
| $r$ an odd prime power $p^j$ | $H/p$ |
| $r=2p^j$ for an odd prime $p$, $j\ge1$ | $H/p$ on one half and $Hp$ on the other |
| $r$ a power of two | $H/4$ on one half and $H$ on the other |
| All other $r$ | $H$ |

Increasing any of these charges can only weaken the resulting estimate.

### Profiles and objective

Let $o(z)\in\{0,1,2\}$ be a measurable order profile of compact support in $(0,\infty)$. Put $d\mu=dz/z^2$, $R=\int o\,d\mu$ and $V=\int_{\{o=2\}}d\mu$. The isolated readings of [J, (16)] at unit contact are

$$
 I_0=0,\qquad I_1(x)=\min(x/2,1-x/2),\qquad
 I_2(x;d)=\min(x,d,2-x).
$$

For independent nonnegative weights $w_i$ at the marks define

$$
 S=\sum_{i=1}^r\left(\int I_{o(z)}(w_i z;d_i)\,d\mu-\gamma_i w_i\right),
 \quad G=S-R,\qquad \mathcal B=\frac{(D-q)V}{G}\quad(G>0).     \tag{2}
$$

The factor $D-q$ is the sum of the local degree minus one at each pole. It is the isolated gap cost for a good prime occurring once. This explains the choice of objective and fixes the model exactly. For one or two marks the bound $I_j\le j/2$ precludes $G>0$ whenever charges are nonnegative.

**Theorem.** For every choice with $G>0$, one has $\mathcal B\ge\beta$. Equality occurs, and forces

$$
 r=12,\quad h=a=b=0,\quad D=48,\quad q=2.                     \tag{3}
$$

These necessary data are not an assertion of uniqueness of the rational function.

## 2. Equal charges and a uniform bound

For an upper estimate replace every $d_i$ by $2/3$ and every $\gamma_i$ by the smallest charge $\gamma$. For any $\tau>0$, a sufficient condition for $S\le R+\tau V$ is

$$
 U(r,\tau)\le e^{2\gamma},
 \quad \log U(r,\tau)=
 \int_0^\infty \max_{j=0,1,2}
 \left\{r I_j(2t/r;2/3)-j-\tau{\bf1}_{j=2}\right\}\frac{dt}{t^2}.       \tag{4}
$$

Indeed this bounds each mark separately by $(R+\tau V)/r$ after substituting $t=rw_i z/2$. Weight zero contributes zero.

Write $x=1+\tau$, $c=r/3$, $d=2r/3$. The optimized value in (4) is

$$
 U(r,\tau)=\frac{r^2}{4(r-1)}
 \begin{cases}
 1 & x\ge r/3,\\[2pt]
 \dfrac{c^2 d^2}{x(2c-x)(c+x)(r-x)} & r/6\le x<r/3,\\[6pt]
 \dfrac{16r^2}{81x(r-x)} & x<r/6.
 \end{cases}                                                \tag{5}
$$

To see this, the first-order graph is $\min(t-1,r-1-t)$. The second-order graph can win only where the first is positive since $I_2\le2I_1$. Before subtracting $\tau$, the increment from the second order has vertices

$$
 (1,0),\quad (c,c-1),\quad (r/2,r/6-1),\quad (d,c-1),\quad (r-1,0).
$$

A triangle with slopes $1,-1$, base $[u,v]$ and midpoint $m$ integrates to $\log(m^2/(uv))$ against $dt/t^2$. Apply this to the first-order graph and to the two peaks. When $x<r/6$ subtract the double-counted triangle between the peaks. This extends [J, Proposition 9] to general $r$.

For $r=12$ and only type A marks, $U(12,\rho)=4=e^{2\gamma}$ since

$$
 11(16-(3-\rho)^2)(64-(3-\rho)^2)=9216.
$$

For $r\ne12$ put $\tau=(3r-7)/32$. Then (4) holds strictly except possibly at

$$ \mathcal S=\{4,6,8,10,14,18,22\}.                         \tag{6} $$

Here are details certifying that no large sizes were missed. Put $m=\varphi(r)/2$. From Euler's product,

$$
 \frac{r^2}{\varphi(r)^3}\le
 \prod_{p\mid r}\frac{p^2}{(p-1)^3}\le4\cdot\frac98.
$$

All factors for $p\ge5$ are at most one. Thus $r^2\le36m^3$. For $r\ge250$ we have $m\ge13$, $r\le6m^2$ and $96m^5<4^m$, the last by induction. Consequently $4r^3<9\cdot 2^{\varphi(r)}$. The last case of (5) gives $U\le 2r/3$ for $r\ge11$ at this $\tau$. After clearing positive factors this follows from

$$
 162(r-1)(3r+25)(29r-25)-12288r^3\ge0,
$$

whose coefficients in $r-11$ are positive. Since $C\ge H/r$, we obtain $U^2<C$ for $r\ge250$.

For the other 239 sizes from $3$ to $249$ outside (6) and $12$, compare the rational square of (5) with $C$. The theorem `uniform_envelope` in [Polygon.lean](Polygon.lean) checks the finite cases and the whole tail. It uses $C\ge H/\delta$, where $\delta=r$ except for the following smaller safe values.

| $r$ | $\delta$ |
|---|---:|
| $9,16,22,26$ | $3,4,11,13$, respectively |
| $12,15,20,24,28,30,36,42$ | $1$ |

The direct arithmetic in [check.py](check.py) uses the schedule itself.

## 3. Unequal charges and mixed marks

For $r\in\mathcal S$ split the marks into $g=r/2$ pairs, one from each charge group. For $r=12$ pair as many type A and B marks together as possible. We shall bound the contribution of a single pair by $(R+\tau V)/g$. If its two weights are zero this is immediate. Otherwise order them $w,tw$ with $w>0$ and $0\le t\le1$. Assign the cheaper charge $\gamma_-$ to $w$ and the dearer $\gamma_+$ to $tw$. This can only increase the gain. Allow either order of the coefficient parameters $d,e$.

The value of $\tau$ for a pair is as follows, with $j$ the number of its type B marks.

| Size | $j$ | $\tau$ |
|---|---:|---:|
| $r\in\mathcal S$ | $0,1,2$ | $(4r-gj-7)/32$ |
| $r=12$ | $0$ | $\rho$ |
| $r=12$ | $1$ | $17/16$ |
| $r=12$ | $2$ | $1$ |

The $12$-point pair of two A marks follows directly from (4). In every other case, with $u=wz$, set

$$
 \begin{aligned}
 F_1(t,u)&=g\big(I_1(u)+I_1(tu)\big)-1,\\
 F_2(t,u)&=g\big(I_2(u;d)+I_2(tu;e)\big)-2-\tau,\\
 J(t)&=\frac1g\int_0^3\max(0,F_1,F_2)\frac{du}{u^2}.
 \end{aligned}
$$

The upper limit $3$ is sufficient because $I_1(u)\le-1/2$ for $u\ge3$ and $I_1(tu)\le1/2$, while $F_2\le2F_1-\tau$. The substitution gives the required pair bound if

$$ J(t)\le\gamma_-+t\gamma_+.                                \tag{7} $$

### Interpolation with a certified error

On $t\in[i/16,(i+1)/16]$, the excess of each concave triangular or trapezoidal summand over its linear interpolant at the endpoints is at most $u/64$ per corner crossed, before multiplication by $g$. Indeed the drop in slope at a corner is $u$, and a hinge of slope drop $u$ on an interval of length $1/16$ deviates by at most $u/64$ from its chord. The shifted corners have coordinates $e,1,2-e$. Taking the maximum of the two graphs and zero respects the interpolated upper bound, since the maximum of interpolants is bounded by the interpolation of the maxima. For a corner $\kappa$ to contribute we must have

$$
 \frac{16\kappa}{i+1}\le u\le\frac{16\kappa}{i}.
$$

No corner occurs in the interval $i=0$ on $0<u<3$. For $1\le i\le15$ let $c_i$ count those $\kappa\in\{e,1,2-e\}$ with $16\kappa<3(i+1)$. Integrating the three possible errors gives an excess over the interpolation of $J$ at most

$$
 \frac{c_i}{64}\log\frac{i+1}{i}.
$$

Write $P_k=\exp(32 J(k/16))$. It now suffices to check at $k=i,i+1$

$$
 P_k^2\left(\frac{i+1}{i}\right)^{c_i}\le C_-^{16}C_+^k,        \tag{8}
$$

with the ratio factor replaced by one for $i=0$. Here $C_\pm=\exp(4\gamma_\pm)$.

### Why these checks use only integers

The upper envelope $M=\max(0,F_1,F_2)$ vanishes near both integration endpoints. Integrating by parts gives $J=\int M'(u)\,du/(gu)$. On a linear segment $[u,v]$ of nonzero slope the corresponding contribution to $P_k$ is $(v/u)^{32M'/g}$, an integer power of a positive rational. All breakpoints are rational at the grid nodes. The Lean proof uses $M=(F_1)_++(F_2-F_1)_+$, valid by $F_2\le2F_1-\tau$ and $x_+=\max(x,0)$. Each term needs only one possible zero per affine segment.

In [TwoRates.lean](TwoRates.lean), `values` returns $96$ times the denominator of $u$ times the two affine values. Between rational endpoints $n/d_0$ and $m/e_0$ with scaled values $a,b$, the slope exponent is $(bd_0-ae_0)/(3g(md_0-ne_0))$. An interior zero lies at $(bn-am)/(bd_0-ae_0)$. These are the formulas in `arc`. Thus `node_bounds` certifies (8) at $17(7\cdot4+3)=527$ nodes, allowing both orders of the parameters. The independent Python check partitions by all pairwise intersections of $0,F_1,F_2$ instead.

Adding the pair bounds, and using §2 for the other sizes, proves

$$
 \begin{array}{ll}
 32G\le(4r-h-7)V & (r\ne12),\\[2pt]
 6G\le\big((6-h)\rho+17h/16\big)V & (r=12,\ h\le6),\\[2pt]
 6G\le\big(17(12-h)/16+h-6\big)V & (r=12,\ h\ge6).
 \end{array}                                                 \tag{9}
$$

These are the three upper bounds in `Integrated` in [Optimal.lean](Optimal.lean).

## 4. The one-pole obstruction

One more ingredient is needed. In a formal optimization over counts, a polynomial of degree $42$ with the right twelve marks would improve the exponent. The marked configuration rules it out. More generally, for $r=12$ and $q=1$ we prove

$$
 a+b\ge1,\qquad
 h=0\ \Longrightarrow\ a+b\ge2,\qquad
 h=1\ \Longrightarrow\ 4a+3b\ge4.                           \tag{10}
$$

Choose a coordinate in which the pole is at infinity. The map is a polynomial. Factoring its two finite fibres and making the factors monic yields

$$
 W Q^2-c=F L^3,\qquad c\ne0, \qquad
 D Q=F'L+3FL',\quad W'Q+2WQ'=D L^2.                    \tag{11}
$$

Here $F,W$ are the simple factors over zero and one. For the derivative identities, differentiate the first equation and use $\gcd(Q,L)=1$. This gives $Q\mid F'L+3FL'$. The two sides have matching degrees by (1), and the quotient is $D$ by leading coefficients. More explicitly, writing $f=\deg F$, $s=\deg W$, $n=\deg L$, $m=\deg Q$, one has $D=f+3n=s+2m$, $m=f+n-1$ and $s+m-1=2n$.

Write $\ell_i,F_i,S_i$ for descending coefficients of $L,F,W$, taking missing coefficients zero, and $q_j$ for those of $D Q$. All three leading coefficients $\ell_0,F_0,S_0$ equal one. Formula (11) gives

$$
 q_j=\sum_i(D-j-2i)\ell_i F_{j-i},\qquad
 E_j=\sum_i(D-2j+i) S_i q_{j-i}-D^2\sum_i\ell_i\ell_{j-i}=0.    \tag{12}
$$

For $1\le j\le n$ the coefficient of $\ell_j$ in $E_j$ is $(j-D)(6j+D)$. Solve successively, then set the subsequent $\ell_j$ to zero and test the residuals $E_j$. All the divisions below are by integers nonzero modulo $1033$.

### 4.1. All twelve marks over zero, with no extras

Equation (1) gives $D=42$, $m=21$, $n=10$. Before moving the pole, let the marks be the twelfth roots of unity and the pole be $\lambda$. If $\lambda$ is zero or infinity, take $F=X^{12}-1$ after inversion if necessary. Otherwise use $X=\lambda/(Z-\lambda)$. Then

$$ F=(1-w)X^{12}+w(X+1)^{12},\qquad w=\frac{\lambda^{12}}{\lambda^{12}-1}\ne0,1. $$

The theorem `degree42_impossible` in [Degree42.lean](Degree42.lean) rules out $Q^2-c=FL^3$ over every field of characteristic zero. It derives $Q'=21L^2$ and $42Q=F'L+3FL'$ directly from the polynomial identity and the degrees, then extracts descending coefficients. The theorem `no_profile_42` in [Obstruction.lean](Obstruction.lean) substitutes the ten forced coefficients and checks a Bézout identity for the next two residuals, giving $w(w-1)=0$. In the axial case $F=X^{12}-1$ the twelfth coefficient gives a nonzero constant instead.

### 4.2. Any nonempty subset of the twelve marks over one, with no extras

Here $D=42-h$ and $n=10$. Rotate the dodecagon so that $1$ belongs to the subset over one. For a pole $\lambda\ne1$, put $w=1/(\lambda-1)$, with $w=0$ at infinity, and $s_{12}(w)=(w+1)^{12}-w^{12}$. The normalized positions of the vertices are

$$
 x_\zeta=\frac{(\zeta-1)s_{12}(w)}{1-w(\zeta-1)},\qquad \zeta^{12}=1.
$$

This is a Möbius map sending the pole to infinity. Its scalar is nonzero for admissible poles. Each $x_\zeta$ is a polynomial of degree at most ten, since the nonconstant denominator divides $s_{12}$. The vertex at $1$ maps to zero. At a removable singularity the polynomial value is $-s_{12}'(w)$.

Form $F,W$ from the assigned vertices. Each coefficient of index $j$ has degree at most $10j$ in $w$, a bound preserved by (12). The two residuals $E_{11},E_{12}$ have degrees at most $110,120$.

The following exact calculation is in `check_mixed` of [extra.py](extra.py). Reduce coefficients modulo $1033$, sending a primitive twelfth root to $14$ of order twelve. Evaluate at $w=0,\ldots,120$, interpolate and take a polynomial gcd. In every case the residuals retain the full degrees $110$ and $120$, and their gcd equals one. This proves their resultant is nonzero in characteristic zero. The reduction is a ring homomorphism on the cyclotomic integer coefficients with the scalar denominators of (12) inverted.

Rotation and inversion of the original coordinate give the dihedral symmetries. The numbers of distinct subsets to check, by $h=1,\ldots,12$, are

$$ 1,6,12,29,38,50,38,29,12,6,1,1. $$

Their sum is 223, including the all-over-one case. Together with §4.1 this proves the first assertion of (10).

### 4.3. All marks over zero, with one extra simple point

Let $G_0$ be the twelve-point polynomial of §4.1 and $z$ the extra point. There are two possibilities

$$
 (F,W,D)=(G_0\cdot(X-z),1,46)
 \quad\text{or}\quad
 (G_0,X-z,45).
$$

In each case $n=11$. For $G_0=(1-w)X^{12}+w(X+1)^{12}$ form $R(w)=\operatorname{Res}_z(E_{12},E_{14})$.

The total degree of $E_j$ in $w,z$ is at most $j$ by (12). Moreover every monomial has weighted degree at least $j$ if $w$ has weight twelve and $z$ has weight one. These statements first hold for $F_i,S_i$ and then follow inductively. The degrees in $z$ of the two residuals are exactly $12,14$, as also checked by their leading coefficients modulo $1033$. Consequently $\deg R\le168$ and $w^{14}\mid R$. Indeed in every term of the Sylvester determinant there are fourteen coefficients of $E_{12}$ and twelve of $E_{14}$, with total $z$-index $168$. The remaining ordinary degree is at most $168$, and the remaining weighted degree is at least $168$.

Write $H(w)=R(w)/w^{14}$. The variable change $X\mapsto-1-X$ exchanges $w$ and $1-w$, moving $z$ as well and changing at most an overall sign after restoring monicity. Thus an admissible solution with $w\ne0,1$ requires both $H(w)=0$ and $H(1-w)=0$.

The procedure `check_extra` interpolates $R$ at $169$ residues modulo $1033$. In both cases $\deg H=154$ is preserved and $\gcd(H(w),H(1-w))=1$. The last column checks the separate polynomial $G_0=X^{12}-1$.

| $D$ | $[w^{168}]R$ | $[w^{14}]R$ | Axial resultant |
|---:|---:|---:|---:|
| 46 | 911 | 382 | 382 |
| 45 | 560 | 909 | 909 |

These nonvanishing resultant checks lift to characteristic zero. This proves the second assertion of (10).

### 4.4. One mark and one extra simple point over one

The only remaining violation of (10) has $h=b=1$ and $a=0$. Now $D=44$, $n=11$. Use §4.2 with $1$ the only marked vertex over one. Thus $W=X(X-z)$. To express the other eleven roots put $v=w(w+1)$ and $s_k=(w+1)^k-w^k$. Before scaling by $s_{12}$ their polynomial is proportional to

$$ \frac{(1+(w+1)X)^{12}-(1+wX)^{12}}{X}. $$

After scaling and making it monic the descending coefficients are

$$ F_0=1,\qquad F_j=\binom{12}{j}s_{12-j}s_{12}^{\,j-1}\quad(1\le j\le11). $$

They are polynomials in $v$ of degree at most $5j$. Indeed each is invariant under $w\mapsto-1-w$ and has degree at most $10j$ in $w$. For explicit evaluation, let $f_k,t_k$ satisfy $u_k=u_{k-1}+vu_{k-2}$ with initial pairs $(0,1)$ and $(2,1)$. Their characteristic roots are $w+1,-w$. For even $k$, $s_k=(2w+1)f_k$, and for odd $k$, $s_k=t_k$. Hence the product in $F_j$ is

$$
 (1+4v)^{\lfloor j/2\rfloor} f_{12}^{\,j-1}
 \begin{cases}
 f_{12-j} & j\text{ even},\\
 t_{12-j} & j\text{ odd}.
 \end{cases}
$$

The residual $E_j$ has $v$-degree at most $5(j-i)$ in its $z^i$ coefficient. The resultants of $E_{12}$ with $E_{13}$ and $E_{14}$ have degrees at most $780$ and $840$ in $v$ by the same Sylvester calculation. The check `check_mixed_extra` evaluates at $841$ residues modulo $1033$. The full degrees persist with leading coefficients $862$ and $191$, and the two resultants are coprime. The check also compares the recurrence with the direct binomial formula at every residue $w$. This finishes (10).

All the modular steps use a prime greater than the interpolation degrees. The script checks leading coefficients to prevent a false inference from a degree drop. Its polynomial arithmetic uses only integers and the Python standard library. The [transcript](verification/Arithmetic.txt) records the results. Sections 4.2–4.4 are computer-assisted proofs outside Lean.

## 5. End of the optimization

Suppose $G>0$. By (9), $V>0$. For $r\ne12$, (1) gives $D-q\ge4r-h-7$. Thus $\mathcal B\ge32>\beta$.

Now let $r=12$, so $D-q=41-h+4a+3b+5(q-1)$. If $h=0$ then (10) gives $D-q\ge46$, with equality only if $q=2$ and $a=b=0$. The bound $G\le\rho V$ proves the assertion.

If $1\le h\le6$, (1) and (10) give $D-q\ge46-2h$. Since $\beta<32$ and $\beta\rho=46$, we have

$$
 6\beta G\le\big(46(6-h)+17\beta h/16\big)V<6(46-2h)V.
$$

For $6<h\le12$ we have $D-q\ge44-h\ge36-h/3$. The last line of (9) yields

$$
 6\beta G\le\beta\big(17(12-h)/16+h-6\big)V<(216-2h)V.
$$

This proves the lower bound and the necessity of (3). The deduction from (1), (9), (10) is `model_optimal` in [Optimal.lean](Optimal.lean).

To attain equality take [J]'s cover and two-band profile. With $T=Z^{12}$ the cover is

$$ f(Z)=-\frac{(T-1)(T-9)^3}{64T^3},\qquad
 1-f(Z)=\frac{(T^2+18T-27)^2}{64T^3}. $$

The marked points are the twelfth roots of unity. The two poles have indices $12,36$ and the displayed factorizations account for all ramification by Riemann–Hurwitz. All weights are $1/6$. Take order one on $[1,11)$, raised to two on $[1+\rho,7-\rho)\cup[5+\rho,11-\rho)$ and zero elsewhere. These are precisely the maximizing intervals of §2. Here $G=\rho V>0$ and $\mathcal B=46/\rho$.

The result therefore rules out a smaller exponent by changing the regular polygon, moving marks between the two fibres or adjusting the nonnegative weights within this model. It leaves open other configurations of marks, other charge formulas, higher-order readings and improvements to the local inequalities.
