# Adapting families of maps to open covers: Lemma B.0.1 of Morrison–Walker, *The Blob Complex*

*A complete informal proof. The argument below is arranged in the exact logical order of
a fully rigorous, machine-checked development of the lemma; no familiarity with that
development is assumed or needed.*

Throughout, $X$ and $T$ are topological spaces with $X$ compact,
$\mathcal U = \{U_\alpha\}_{\alpha \in \iota}$ is an open cover of $X$ indexed by an
arbitrary set $\iota$, and $\{r_\alpha\}$ is a partition of unity subordinate to
$\mathcal U$: each $r_\alpha : X \to [0,1]$ is continuous, the family of supports is
locally finite, $\sum_\alpha r_\alpha = 1$, and the closure of
$\{x : r_\alpha(x) \ne 0\}$ is contained in $U_\alpha$ for every $\alpha$. (We do
**not** assume that all but finitely many $r_\alpha$ vanish identically; this is
*deduced* from compactness in Proposition 3.1 below.)

$P \subseteq \mathbb R^k$ is a convex linear polyhedron: the convex hull of a finite
set. We write $\operatorname{conv}(A)$ for convex hulls. The same integer $k$ serves
both as the ambient dimension of $P$ and as the adaptation constant ("at most $k$ of
the $U_\alpha$"); this coincidence is faithful to the statement being proved ($P$ is a
$k$-parameter family) and is load-bearing: the counting argument of Step 5 closes
precisely because a simplex in $\mathbb R^k$ has at most $k+1$ vertices.

## 0. The precise statement proved

Some conventions, making the terms of the statement precise.

* A **(polyhedral) subdivision** of $P$ is a finite geometric simplicial complex $K$ in
  $\mathbb R^k$ whose underlying space (the union of the closed simplices) is exactly
  $P$. A *geometric simplicial complex* is a collection of nonempty finite affinely
  independent vertex sets ("faces"), closed under passing to nonempty subsets, such
  that for any two faces $\sigma, \tau$ one has
  $\operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau) \subseteq
  \operatorname{conv}(\sigma \cap \tau)$ (simplices meet along common faces). A
  **facet** is a face maximal under inclusion; its **closed cell** is its convex hull.

* A family $f : P' \times X \to T$ (for any parameter space $P'$) is **supported** on
  $S \subseteq X$ if $f(p,x) = f(p',x)$ for all $p, p'$ whenever $x \notin S$. It is
  **adapted to $\mathcal U$ (with constant $k$)** if it is supported on the union of at
  most $k$ of the $U_\alpha$.

* An **extreme subset** (or **face**) of $P$ is a subset $Q \subseteq P$ such that
  whenever a point of $Q$ is written as $ta + (1-t)b$ with $a, b \in P$ and
  $0 < t < 1$, both $a$ and $b$ lie in $Q$.

* A **boundary subpolyhedron** of $P$ is a subset $Q \subseteq P$ such that $Q$ is the
  convex hull of a finite set, $Q$ is contained in the intrinsic frontier of $P$ (the
  frontier of $P$ inside its affine span), and $Q$ is an extreme subset of $P$. This is
  the precise reading of "convex linear subpolyhedron of $\partial P$". The extremality
  condition matters: without it, every singleton $\{q\}$ with $q$ a non-vertex boundary
  point would qualify; a family with one-point parameter space is supported on the
  *empty* set, so clause (4) below would force $F(\cdot, q, \cdot)$ to be constant in
  the time direction at every boundary point $q$ — and a homotopy frozen on all of
  $\partial P$ cannot in general achieve the adaptation of clause (2), making the
  statement false under the weaker reading.

**Theorem A (continuous case).** *For every continuous $f : P \times X \to T$ there is
a continuous $F : [0,1] \times P \times X \to T$ such that:*

1. $F(0, \cdot, \cdot) = f$;
2. *there is a subdivision $K$ of $P$ such that for every facet $D$ of $K$, the
   restriction of $F(1,\cdot,\cdot)$ to $\operatorname{conv}(D) \times X$ is adapted to
   $\mathcal U$ with constant $k$;*
3. *if $f$ is supported on $S \subseteq X$, then $F$, as a family parametrized by
   $[0,1]\times P$, is supported on $S$;*
4. *for every boundary subpolyhedron $Q \subseteq P$: if $f|_{Q\times X}$ is supported
   on $S' \subseteq X$, then $F|_{[0,1]\times Q\times X}$ is supported on $S'$.*

**Theorem B (bi-Lipschitz case).** *Let in addition $X, T$ be metric spaces ($X$
compact), and give $P \times X$ the metric $d((p,x),(p',x')) = \max(d(p,p'),
d(x,x'))$. Suppose each slice $f(p,\cdot) : X \to T$ is a homeomorphism
$\mathrm{slice}(p)$, that $f$ is (jointly) Lipschitz with constant $L$, and that all
the inverses $\mathrm{slice}(p)^{-1}$ are Lipschitz with the same constant $L$. Then
there are $F$ as in Theorem A, a constant $L'$, and homeomorphisms
$\mathrm{Slice}(t,p) : X \to T$, such that:*

1. $F(0,\cdot,\cdot) = f$;
2. $F(t,p,x) = \mathrm{Slice}(t,p)(x)$ *for all $t, p, x$;*
3. *adaptation at time 1 on the facets of a subdivision, as in Theorem A(2);*
4. *global support preservation, as in Theorem A(3);*
5. *boundary support preservation, as in Theorem A(4);*
6. *every $\mathrm{Slice}(t,p)$ is $L'$-Lipschitz;*
7. *every $\mathrm{Slice}(t,p)^{-1}$ is $L'$-Lipschitz.*

## 1. Architecture of the proof

Every homotopy $F$ we construct has the special form
$$ F(t,p,x) \;=\; f\bigl(u(t,p,x),\, x\bigr), $$
where $u : [0,1] \times P \times X \to P$ is a continuous **reparametrization of the
parameter polyhedron**: at each time $t$ and point $x \in X$, the parameter $p$ is
moved to a new parameter $u(t,p,x) \in P$, and $f$ is evaluated there. The proof splits
into:

* **Step 2** (reduction): conclusions (1)–(4) of Theorem A follow formally from three
  properties of $u$;
* **Steps 3–8** (the geometric core): construction of $u$ from a "handle family", and
  construction of the handle family itself, via a general-position vertex labelling on
  a fine triangulation of $P$;
* **Step 9** (analysis): the bi-Lipschitz refinement, where the reparametrization is
  additionally made Lipschitz in $x$ with a *small* constant, and a fixed-point
  argument shows each slice of $F$ remains a bi-Lipschitz homeomorphism.

Two pieces of general-purpose geometric infrastructure are developed on the way and
used throughout: the existence of triangulations of polytopes (Step 7) and the
barycentric subdivision with its mesh estimate (Step 8).

## 2. Reduction to a reparametrization

**Proposition 2.1.** *Suppose $u : [0,1]\times P \times X \to P$ is continuous and:*

  (i) $u(0,p,x) = p$ for all $p, x$;

  (ii) *there is a subdivision $K$ of $P$ such that for every facet $D$ of $K$, the
  family $(p,x) \mapsto f(u(1,p,x),x)$, restricted to $\operatorname{conv}(D) \times
  X$, is adapted to $\mathcal U$ with constant $k$;*

  (iii) ($u$ is **face-preserving**) *for every boundary subpolyhedron $Q$ of $P$: if
  $p \in Q$ then $u(t,p,x) \in Q$ for all $t, x$.*

*Then $F(t,p,x) := f(u(t,p,x),x)$ satisfies conclusions (1)–(4) of Theorem A.*

*Proof.* $F$ is continuous as a composition of continuous maps. (1) is immediate from
(i). (2) is exactly (ii). For (3), suppose $f$ is supported on $S$ and $x \notin S$;
then $f(q,x) = f(q',x)$ for *all* $q, q' \in P$, in particular for $q = u(t,p,x)$ and
$q' = u(t',p',x)$; so $F$ is supported on $S$ — note this uses nothing about $u$
beyond its taking values in $P$. For (4), suppose $f|_{Q \times X}$ is supported on
$S'$ and $x \notin S'$; given $(t,p)$ and $(t',p')$ with $p, p' \in Q$, property (iii)
puts $u(t,p,x)$ and $u(t',p',x)$ in $Q$, where the support hypothesis applies and gives
$f(u(t,p,x),x) = f(u(t',p',x),x)$. $\blacksquare$

So it remains to construct $u$ satisfying (i)–(iii). Note that (iii) is the only place
the extremality condition on boundary subpolyhedra is used, and it is used through
convexity: we will keep $u(t,p,x)$ a convex combination of points of $Q$.

## 3. The reparametrization from a handle family

**Definition 3.0.** A **handle family** for the data $(P, \mathcal U, \{r_\alpha\},
k)$ is a subdivision $K$ of $P$ together with continuous self-maps $g_\alpha : P \to P$
(one per index $\alpha$) such that:

  (a) (**face preservation**) for every $\alpha$, either $r_\alpha \equiv 0$, or
  $g_\alpha$ maps every boundary subpolyhedron of $P$ into itself;

  (b) (**general position, $\le k$ per cell**) for every facet $D$ of $K$ there is a
  set $A$ of at most $k$ indices such that for every $\alpha \notin A$, the map
  $g_\alpha$ is *constant* on the closed cell $\operatorname{conv}(D)$.

**Proposition 3.1** (finiteness of active indices)**.** *The set of $\alpha$ with
$r_\alpha \not\equiv 0$ is finite.*

*Proof.* The supports of the $r_\alpha$ form a locally finite family of subsets of the
compact space $X$; a locally finite family in a compact space has only finitely many
nonempty members. $\blacksquare$

Call these finitely many indices **active**, and let $N$ be their number.

**Proposition 3.2.** *Given a handle family $(K, \{g_\alpha\})$, the map*
$$ u(t,p,x) \;:=\; (1-t)\,p \;+\; t \sum_\alpha r_\alpha(x)\, g_\alpha(p) $$
*is a well-defined continuous map $[0,1]\times P\times X \to P$ satisfying (i)–(iii)
of Proposition 2.1 (with the same $K$ in (ii)).*

*Proof.* The inner sum $\sigma(p,x) := \sum_\alpha r_\alpha(x)\,g_\alpha(p)$ is a
convex combination — the weights $r_\alpha(x)$ are nonnegative and sum to $1$, and
only finitely many are nonzero — of the points $g_\alpha(p) \in P$; since $P$ is
convex (a convex hull), $\sigma(p,x) \in P$, and then $u(t,p,x) = (1-t)p +
t\,\sigma(p,x) \in P$ likewise. Continuity of $\sigma$ jointly in $(p,x)$ follows from
local finiteness of the partition of unity (locally, the sum is a finite sum of
continuous functions), and then $u$ is continuous.

(i) is clear: $u(0,p,x) = p$.

(ii): Fix a facet $D$ of $K$ and take the exceptional index set $A$, $|A| \le k$, from
(b). We claim the family $(p,x) \mapsto f(u(1,p,x),x)$ on
$\operatorname{conv}(D) \times X$ is supported on $\bigcup_{\alpha\in A} U_\alpha$. So
let $x \notin \bigcup_{\alpha \in A} U_\alpha$ and $p, p' \in \operatorname{conv}(D)$;
it suffices to show $u(1,p,x) = u(1,p',x)$, i.e.
$\sum_\alpha r_\alpha(x) g_\alpha(p) = \sum_\alpha r_\alpha(x) g_\alpha(p')$. Compare
termwise: for $\alpha \in A$ we have $x \notin U_\alpha$, and subordination
($\overline{\operatorname{supp}\, r_\alpha} \subseteq U_\alpha$) gives
$r_\alpha(x)=0$, so the terms vanish; for $\alpha \notin A$, $g_\alpha$ is constant on
$\operatorname{conv}(D)$, so $g_\alpha(p) = g_\alpha(p')$. Thus the restricted family
is adapted with constant $k$.

(iii): Let $Q$ be a boundary subpolyhedron and $p \in Q$. Being the convex hull of a
finite set, $Q$ is convex. In the sum $\sigma(p,x)$, only indices with
$r_\alpha(x) \ne 0$ contribute; such $\alpha$ have $r_\alpha \not\equiv 0$, so by (a)
$g_\alpha$ preserves $Q$, giving $g_\alpha(p) \in Q$. Hence $\sigma(p,x)$, a convex
combination of points of $Q$, lies in $Q$, and so does
$u(t,p,x) = (1-t)p + t\,\sigma(p,x)$. $\blacksquare$

It remains to construct a handle family. This splits into a trivial regime and the
genuine geometric construction.

**Proposition 3.3** (trivial regime)**.** *If $N \le k$, a handle family exists.*

*Proof.* If $P = \emptyset$ everything is vacuous (any subdivision of $P$ works, e.g.
the one from Theorem 7.1, and there are no points $p$ at which conditions must be
checked). Otherwise fix $p_0 \in P$; take any subdivision $K$ of $P$ (Theorem 7.1), and
set $g_\alpha := \mathrm{id}_P$ for active $\alpha$ and $g_\alpha :\equiv p_0$ for
inactive $\alpha$. Condition (a): active handles are the identity, which preserves
everything; inactive $\alpha$ have $r_\alpha \equiv 0$. Condition (b): on every facet
take $A$ := the set of active indices, of size $N \le k$; all other handles are
constant maps. $\blacksquare$

**Theorem 3.4** (main geometric input; proved in Steps 4–5, using the infrastructure
of Steps 7–8)**.** *If $N > k$, a handle family exists.*

Granting Theorem 3.4, Propositions 2.1 and 3.2 complete the proof of Theorem A.

## 4. From vertex labellings to handles

The handles of Theorem 3.4 are produced in two stages: first a combinatorial **vertex
labelling** family on a suitable subdivision, then its **affine realization** as
continuous self-maps.

**Definition 4.0.** Let $K$ be a subdivision of $P$. A **labelling** assigns to each
vertex $q$ of $K$ a point $\ell(q) \in \mathbb R^k$. A family $\{\ell_\alpha\}$ of
labellings is **admissible** if:

  (L1) every value $\ell_\alpha(q)$ lies in $P$;

  (L2) for every *active* $\alpha$ and every extreme subset $Q$ of $P$: every vertex
  $q$ of $K$ lying in $Q$ has $\ell_\alpha(q) \in Q$ ("face-respecting");

  (L3) for every facet $D$ of $K$ there is a set $A$ of at most $k$ indices such that
  for $\alpha \notin A$, the labelling $\ell_\alpha$ is constant on the vertex set
  $D$.

We first record the key convexity fact used to transfer (L2) to the realized handles.

**Lemma 4.1** (support of a convex combination inside a face)**.** *Let $Q$ be an
extreme subset of the convex set $P$, and suppose a point of $Q$ is written as a
convex combination, with all weights strictly positive, of finitely many points of
$P$. Then all those points lie in $Q$.*

*Proof.* Induction on the number of points. One point is trivial. Given
$y_0 = a\,q + b\,z \in Q$ with $a, b > 0$, $a + b = 1$, $q \in P$, and $z$ the
renormalized convex combination of the remaining points (which lies in $P$ by
convexity): extremality applied to this expression gives $q \in Q$ and $z \in Q$ (if
$q = z$ this is immediate, since then $y_0 = q = z$); apply the inductive hypothesis
to $z$ with the renormalized (still strictly positive) weights. $\blacksquare$

**Proposition 4.2** (realization of one labelling)**.** *Let $K$ be a subdivision of
the convex polytope $P$ and $\ell$ a labelling whose values lie in $P$. Then there is
a continuous map $G : P \to P$ with the* **carrier-hull property**: *whenever
$p \in \operatorname{conv}(\sigma)$ for a face $\sigma$ of $K$, one has
$G(p) \in \operatorname{conv}(\ell(\sigma))$.*

*Proof.* For each face $\sigma$ of $K$, its vertex set is affinely independent, so
there is an affine map $A_\sigma : \mathbb R^k \to \mathbb R^k$ with
$A_\sigma(q) = \ell(q)$ for every vertex $q \in \sigma$. (Coordinatewise, one needs an
affine functional with prescribed values on an affinely independent finite set: fix a
base point $p_0 \in \sigma$; the difference vectors $q - p_0$,
$q \in \sigma \smallsetminus \{p_0\}$, are linearly independent, so a linear functional
taking prescribed values on them exists — extend to a basis — and one translates.)

Any two of these agree where they must: if
$p \in \operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau)$, then by the
complex axiom $p \in \operatorname{conv}(\sigma \cap \tau)$, which lies in the affine
span of $\sigma \cap \tau$; the affine maps $A_\sigma$ and $A_\tau$ agree on
$\sigma \cap \tau$ (both equal $\ell$ there), hence on its affine span, hence at $p$.

Since the underlying space of $K$ is $P$, every $p \in P$ lies in some closed cell;
define $G(p) := A_\sigma(p)$ for any face $\sigma$ whose closed cell contains $p$
(well defined by the previous paragraph). The closed cells
$\operatorname{conv}(\sigma)$, $\sigma$ ranging over the finitely many faces, form a
finite closed cover of $P$ on each member of which $G$ is (affine, hence) continuous,
so $G$ is continuous.

Carrier-hull property: if $p \in \operatorname{conv}(\sigma)$, then
$G(p) = A_\sigma(p) \in A_\sigma(\operatorname{conv} \sigma) =
\operatorname{conv}(A_\sigma(\sigma)) = \operatorname{conv}(\ell(\sigma))$, as affine
maps commute with convex hulls. Finally $G$ maps into $P$: each
$\operatorname{conv}(\ell(\sigma)) \subseteq P$ since $\ell(\sigma) \subseteq P$ and
$P$ is convex. $\blacksquare$

**Proposition 4.3** (handles from labellings)**.** *Let $K$ be a subdivision of $P$
and $\{\ell_\alpha\}$ an admissible labelling family. Let $g_\alpha : P \to P$ be the
realization of $\ell_\alpha$ from Proposition 4.2. Then $(K, \{g_\alpha\})$ is a
handle family.*

*Proof.* **(b), constancy:** Fix a facet $D$ and the set $A$ from (L3). For
$\alpha \notin A$, $\ell_\alpha$ is constant on $D$, say with value $z$; the
carrier-hull property gives, for every $p \in \operatorname{conv}(D)$,
$g_\alpha(p) \in \operatorname{conv}(\{z\}) = \{z\}$; so $g_\alpha$ is constant on the
closed cell.

**(a), face preservation:** Let $\alpha$ be active (otherwise there is nothing to
prove), let $Q$ be a boundary subpolyhedron (a polytope, and an extreme subset of
$P$), and let $p \in Q$. Choose a face $\sigma$ of $K$ with
$p \in \operatorname{conv}(\sigma)$ and write $p$ as a convex combination of the
vertices of $\sigma$; discard the vertices of weight zero, leaving a subset
$\tau \subseteq \sigma$ (again a face of $K$, being a nonempty subset of a face) with
$p \in \operatorname{conv}(\tau)$ and all weights strictly positive. By Lemma 4.1
(applied to the extreme subset $Q$ and this positive combination), every vertex of
$\tau$ lies in $Q$. By (L2), $\ell_\alpha$ maps every vertex of $\tau$ into $Q$. By
the carrier-hull property applied to $\tau$,
$g_\alpha(p) \in \operatorname{conv}(\ell_\alpha(\tau)) \subseteq
\operatorname{conv}(Q) = Q$. $\blacksquare$

So Theorem 3.4 reduces to: *if $N > k$, an admissible labelling family exists on some
subdivision of $P$.* This is Step 5.

## 5. The quantile labelling family

This is the general-position heart of the proof, playing the role of the original
argument's "handles in general position". The idea: give each active index $\alpha$ a
distinct threshold $t_\alpha \in (0,1)$; a point $q$ of the polytope, with barycentric
weights $(w_u)_{u \in \sigma}$ in a coarse simplex $\sigma$, is labelled by the vertex
at which the *cumulative* weight — accumulated in a fixed global order on the
vertices — first reaches $t_\alpha$. On a sufficiently fine refinement, each
cumulative weight oscillates, over any single top cell, by less than the spacing
between thresholds, so at most $|\sigma| - 1 \le k$ of the labellings can be
non-constant on that cell.

If $P = \emptyset$, take any subdivision and any labelling; all conditions are
vacuous. So assume $P \ne \emptyset$ and fix $p_0 \in P$.

### 5.1 The data

* **A coarse subdivision.** Let $T_0$ be any subdivision of $P$ (Theorem 7.1). (In the
  bi-Lipschitz case, Step 9, we will instead take $T_0$ of mesh $\le \delta$, using
  Theorem 8.5; nothing else changes.)

* **Thresholds.** Enumerate the $N$ active indices as $\alpha_0, \dots, \alpha_{N-1}$
  and set $t_{\alpha_j} := (j+1)/(N+1)$. Then each $t_\alpha \in (0,1)$ and distinct
  active thresholds differ by at least $\mathrm{gap} := 1/(N+1) > 0$.

* **Barycentric coordinate functionals.** For each face $\sigma$ of $T_0$ (an affinely
  independent finite set), choose affine functionals
  $W_{\sigma,u} : \mathbb R^k \to \mathbb R$, one per vertex $u \in \sigma$, whose
  restrictions to $\operatorname{conv}(\sigma)$ are the barycentric coordinates: for
  $q \in \operatorname{conv}(\sigma)$, all $W_{\sigma,u}(q) \ge 0$,
  $\sum_{u\in\sigma} W_{\sigma,u}(q) = 1$, and
  $\sum_{u\in\sigma} W_{\sigma,u}(q)\,u = q$. (Existence: prescribe the values
  $\delta_{u,v}$ on the affinely independent set $\sigma$, as in Proposition 4.2. On
  $\operatorname{conv}(\sigma)$, these values are the barycentric coordinates because
  an affine functional applied to a convex combination is the corresponding
  combination of its vertex values.) By affine independence, barycentric weights are
  *unique*: two weight systems on $\sigma$ with equal (unit) total mass representing
  the same point agree.

* **A global vertex order.** Fix the lexicographic order $\preceq$ on $\mathbb R^k$
  (any linear order would do). For a face $\sigma$, weights $w$, and a vertex
  $v \in \sigma$, the **cumulative weight** is
  $$ \mathrm{cum}_\sigma(w, v) \;:=\; \sum_{u \in \sigma,\; u \preceq v} w(u). $$

### 5.2 The quantile vertex

For a face $\sigma$, weights $w$, and a threshold $t$, define the **quantile vertex**
$\mathrm{qv}_\sigma(w,t)$ to be the $\preceq$-least vertex $v \in \sigma$ with
$t \le \mathrm{cum}_\sigma(w,v)$, when one exists.

**Lemma 5.2.1.** *If $w \ge 0$ on $\sigma$, $\sum_{u\in\sigma} w(u) = 1$,
$\sigma \ne \emptyset$ and $0 < t \le 1$, then the quantile vertex exists, lies in
$\sigma$, and carries strictly positive weight:
$w(\mathrm{qv}_\sigma(w,t)) > 0$.*

*Proof.* At the $\preceq$-greatest vertex the cumulative weight is the total weight
$1 \ge t$, so the defining set is nonempty and $v := \mathrm{qv}_\sigma(w,t) \in
\sigma$. By minimality of $v$, the total weight of $\{u \in \sigma : u \prec v\}$ is
$< t$: it equals $\mathrm{cum}_\sigma(w,u)$ at the $\preceq$-greatest such $u$ if one
exists, and $0 < t$ otherwise. Since
$\mathrm{cum}_\sigma(w,v) = \bigl(\text{total weight below } v\bigr) + w(v) \ge t$, we
get $w(v) > 0$. $\blacksquare$

**Lemma 5.2.2** (the quantile depends only on the support)**.** *Let
$\delta \subseteq \sigma$, with $w$ as in Lemma 5.2.1 and $w(u) = 0$ for every
$u \in \sigma \smallsetminus \delta$, $\delta \ne \emptyset$, $0 < t \le 1$. Then
$\mathrm{qv}_\sigma(w,t) = \mathrm{qv}_\delta(w,t)$.*

*Proof.* For $v \in \delta$, $\mathrm{cum}_\delta(w,v) = \mathrm{cum}_\sigma(w,v)$
(the discarded terms vanish). The vertex $v_0 := \mathrm{qv}_\sigma(w,t)$ has positive
weight (Lemma 5.2.1), hence lies in $\delta$; it satisfies the threshold inequality
with respect to $\delta$ as well, and it is $\preceq$-minimal among vertices of
$\delta$ satisfying it (being minimal even in the larger $\sigma$). So it is the
quantile vertex of $\delta$. $\blacksquare$

**Lemma 5.2.3** (the quantile depends only on the threshold predicate)**.** *If two
weight systems $w, w'$ on the same $\sigma$ satisfy
$\bigl(t \le \mathrm{cum}_\sigma(w,v)\bigr) \Leftrightarrow
\bigl(t \le \mathrm{cum}_\sigma(w',v)\bigr)$ for every vertex $v \in \sigma$, then
they have the same quantile vertex.* (Immediate: the quantile is defined from this
predicate.)

### 5.3 The labelling and its consistency

Since the space of $T_0$ is $P$, choose for each $q \in P$ a **carrier face**
$\mathrm{cf}(q)$ of $T_0$ with $q \in \operatorname{conv}(\mathrm{cf}(q))$. Define,
for active $\alpha$,
$$ \ell_\alpha(q) \;:=\; \mathrm{qv}_{\mathrm{cf}(q)}\bigl(W_{\mathrm{cf}(q),\cdot}(q),\;
   t_\alpha\bigr) \qquad (q \in P), $$
i.e. the quantile vertex of the carrier face for the barycentric weights of $q$ and
the threshold $t_\alpha$; and $\ell_\alpha :\equiv p_0$ for inactive $\alpha$.

**Lemma 5.3.1** (consistency)**.** *Let $\sigma, \sigma'$ be faces of $T_0$ with
$q \in \operatorname{conv}(\sigma) \cap \operatorname{conv}(\sigma')$, and
$0 < t \le 1$. Then the quantile vertices of $q$ computed in $\sigma$ and in $\sigma'$
(each with its own barycentric weights) coincide.*

*Proof.* By the complex axiom, $q \in \operatorname{conv}(\sigma \cap \sigma')$; set
$\delta := \sigma \cap \sigma'$ (nonempty, hence a face of $T_0$). The barycentric
weights of $q$ with respect to $\sigma$ vanish on $\sigma \smallsetminus \delta$ and
restrict on $\delta$ to the barycentric weights with respect to $\delta$: indeed, the
system "(weights of $q$ w.r.t. $\delta$) extended by zero" is a competing weight
system on $\sigma$ representing $q$ with total mass 1, so by uniqueness of barycentric
coordinates it *is* the $\sigma$-system. By Lemma 5.2.2, the quantile in $\sigma$
equals the quantile in $\delta$ computed with the $\sigma$-weights; by Lemma 5.2.3
(the cumulative weights over $\delta$ of the $\sigma$-weights and the
$\delta$-weights agree termwise), that equals the quantile in $\delta$ with the
$\delta$-weights. Symmetrically for $\sigma'$. $\blacksquare$

In particular $\ell_\alpha(q)$ is independent of the choice of carrier face, and can
be computed in *any* face of $T_0$ whose closed cell contains $q$.

### 5.4 The fine subdivision and verification of (L1)–(L3)

Each $W_{\sigma,u}$ is affine on $\mathbb R^k$, hence Lipschitz; summing, each
function $q \mapsto \mathrm{cum}_\sigma(W_{\sigma,\cdot}(q), v)$ is Lipschitz; and
since $T_0$ has finitely many faces (each with finitely many vertices) there is a
single constant $C \ge 0$ such that
$$ \bigl|\mathrm{cum}_\sigma(W_{\sigma,\cdot}(q),v) -
   \mathrm{cum}_\sigma(W_{\sigma,\cdot}(q'),v)\bigr| \;\le\; C\,\|q - q'\| $$
for all faces $\sigma$ of $T_0$, all $v$, and all $q, q' \in \mathbb R^k$.

Choose $\varepsilon > 0$ with $C\varepsilon < \mathrm{gap}$, and let
$K :=$ the $r$-fold barycentric subdivision of $T_0$, with $r$ large enough that $K$
has mesh $\le \varepsilon$ (Theorem 8.5): every two vertices of a common face of $K$
are within $\varepsilon$. Note (Lemma 8.6, iterated) that every face of $K$ lies in
the closed cell of a single face of $T_0$.

We verify that $\{\ell_\alpha\}$ is admissible on $K$.

**(L1).** For active $\alpha$ and $q$ a vertex of $K$ — in particular $q \in P$:
$\ell_\alpha(q)$ is a vertex of the face $\mathrm{cf}(q)$ of $T_0$ (the quantile
vertex exists by Lemma 5.2.1, since $0 < t_\alpha \le 1$), hence lies in $P$. For
inactive $\alpha$, $\ell_\alpha(q) = p_0 \in P$.

**(L2).** Let $\alpha$ be active, $Q$ an extreme subset of $P$, and $q$ a vertex of
$K$ lying in $Q$. Write $q$ as the barycentric combination of the vertices of
$\mathrm{cf}(q)$ and discard zero weights, leaving a positively weighted convex
combination of a subset $s_0 \subseteq \mathrm{cf}(q)$ of points of $P$. By Lemma 4.1,
$s_0 \subseteq Q$. The quantile vertex has strictly positive weight (Lemma 5.2.1),
hence belongs to $s_0 \subseteq Q$. So $\ell_\alpha(q) \in Q$.

**(L3).** Fix a facet $D$ of $K$ and let $\sigma$ be a face of $T_0$ with
$D \subseteq \operatorname{conv}(\sigma)$. Let $v_{\max}$ be the $\preceq$-greatest
vertex of $\sigma$. Define
$$ A \;:=\; \{\alpha \text{ active} : \ell_\alpha \text{ is not constant on } D\}. $$
(Inactive labellings are globally constant, so this is the right exceptional set; it
remains to bound $|A| \le k$.)

First, by consistency (Lemma 5.3.1), for every $q \in D$ the label $\ell_\alpha(q)$
equals the quantile vertex of $q$ computed *in $\sigma$*.

*Claim: each $\alpha \in A$ "straddles" some vertex $v \in \sigma \smallsetminus
\{v_{\max}\}$, meaning: there are $q, q' \in D$ with*
$$ \mathrm{cum}_\sigma(W_{\sigma,\cdot}(q), v) \;<\; t_\alpha \;\le\;
   \mathrm{cum}_\sigma(W_{\sigma,\cdot}(q'), v). $$
Indeed, if for every $v \in \sigma$ the predicate
"$t_\alpha \le \mathrm{cum}_\sigma(W_{\sigma,\cdot}(\cdot), v)$" were constant on $D$,
then by Lemma 5.2.3 the quantile vertex would be constant on $D$, contradicting
$\alpha \in A$. And at $v = v_{\max}$ the cumulative weight is the total weight, which
is $1 \ge t_\alpha$ for every $q \in D$ — the predicate never varies there — so the
straddled vertex can be taken $\ne v_{\max}$.

*Claim: distinct $\alpha \ne \beta$ in $A$ straddle distinct vertices.* The points of
$D$ are vertices of a common face of $K$, hence pairwise within $\varepsilon$; by the
Lipschitz bound, for each fixed $v$ the values
$\mathrm{cum}_\sigma(W_{\sigma,\cdot}(q), v)$, $q \in D$, all lie in an interval of
length $\le C\varepsilon$. If $\alpha$ straddles $v$, then $t_\alpha$ lies in the
interval $\bigl(\min_{q\in D} \mathrm{cum}_\sigma(W_{\sigma,\cdot}(q),v),\;
\max_{q\in D}\mathrm{cum}_\sigma(W_{\sigma,\cdot}(q),v)\bigr]$, of length
$\le C\varepsilon$. If $\beta \ne \alpha$ straddled the same $v$, then
$|t_\alpha - t_\beta| \le C\varepsilon < \mathrm{gap}$, contradicting the threshold
separation.

So $\alpha \mapsto (\text{a straddled vertex})$ injects $A$ into
$\sigma \smallsetminus \{v_{\max}\}$, giving
$|A| \le |\sigma| - 1 \le k$, since a face of a subdivision in $\mathbb R^k$, being
affinely independent, has at most $k+1$ vertices. This proves (L3), completing the
admissible labelling family, hence (via Step 4) Theorem 3.4, hence Theorem A.
$\blacksquare$

## 6. (Interlude) What remains

Two pieces of infrastructure were used above and remain to be proved: every polytope
has a subdivision (used for $T_0$ and in the trivial regime), and iterated barycentric
subdivision refines any subdivision to arbitrarily small mesh. These are Steps 7
and 8.

## 7. Every polytope admits a subdivision

**Theorem 7.1.** *For every finite $S \subseteq \mathbb R^k$, the polytope
$\operatorname{conv}(S)$ admits a subdivision (a finite simplicial complex with
underlying space $\operatorname{conv}(S)$).*

The proof is by strong induction on $|S|$, with four cases.

**Case 1: $S$ affinely independent.** Take the full simplex on $S$: the faces are all
nonempty subsets of $S$. Affine independence passes to subsets; downward closure is
clear; and the gluing condition
$\operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau) \subseteq
\operatorname{conv}(\sigma\cap\tau)$ holds for subsets of an affinely independent set
(faces of a simplex meet along faces, by uniqueness of barycentric coordinates). The
space is $\operatorname{conv}(S)$ (the top face). The face set is finite.

**Case 2: some $v \in S$ is redundant**, i.e.
$v \in \operatorname{conv}(S \smallsetminus \{v\})$. Then
$\operatorname{conv}(S) = \operatorname{conv}(S \smallsetminus \{v\})$, and the
inductive hypothesis applies to $S \smallsetminus \{v\}$.

**Case 3: not Case 1 or 2, and some $v \in S$ is an apex**: $S \smallsetminus \{v\}
\ne \emptyset$ and $v$ is not in the affine span of $S \smallsetminus \{v\}$. Let $K$
be a subdivision of $P' := \operatorname{conv}(S \smallsetminus \{v\})$ (inductive
hypothesis) and form the **cone** on $K$ with apex $v$: its faces are the faces
$\sigma$ of $K$, the sets $\{v\} \cup \sigma$ for $\sigma$ a face of $K$, and
$\{v\}$. We check this is a simplicial complex:

* *Affine independence*: $\{v\}\cup\sigma$ is affinely independent because $\sigma$
  is and $v$ lies off the affine span of $K$'s space (which contains $\sigma$).
* *Downward closure*: a nonempty subset of $\{v\}\cup\sigma$ either omits $v$ (then it
  is a subset of $\sigma$, a face of $K$) or is $\{v\}\cup\sigma'$ for a subset
  $\sigma' \subseteq \sigma$ (a face of $K$ if nonempty, else the face $\{v\}$).
* *Gluing*: the key observation is **uniqueness of the apex height**: if
  $(1-a)v + a\,b = (1-a')v + a'\,b'$ with $b, b'$ in the affine span of $P'$ and
  $a \ne a'$, then one can solve for $v$ as an affine combination of $b$ and $b'$,
  putting $v$ in that span — contradiction; so $a = a'$. Given this, a point in the
  intersection of two cone cells $\operatorname{conv}(\{v\}\cup\sigma)$ and
  $\operatorname{conv}(\{v\}\cup\tau)$ has a common height $a$; if $a = 0$ the point
  is $v$; otherwise the base points agree and lie in
  $\operatorname{conv}(\sigma)\cap\operatorname{conv}(\tau) \subseteq
  \operatorname{conv}(\sigma\cap\tau)$ (gluing in $K$), so the point lies in
  $\operatorname{conv}(\{v\}\cup(\sigma\cap\tau))$. The mixed cases (one cell coned,
  one not) are handled the same way: a point of $\operatorname{conv}(\sigma)$
  ($\sigma$ a face of $K$) lies in the affine span of $P'$, so its height in any cone
  representation is $1$, reducing again to gluing in $K$.

The space of the cone is the join $\{(1-a)v + a\,b : a \in [0,1],\ b \in P'\}$, which
equals $\operatorname{conv}(\{v\} \cup (S\smallsetminus\{v\})) =
\operatorname{conv}(S)$. Finiteness is clear.

**Case 4: none of the above** — $S$ is affinely dependent, irredundant (no vertex in
the hull of the others), and *flat*: every $v \in S$ lies in the affine span of
$S \smallsetminus \{v\}$. (The simplest example: the four corners of a square.) Here
one uses the **regular (lower-envelope) triangulation**, which we now construct. (The
regular triangulation in fact works for arbitrary finite $S$, making Cases 1–3
logically dispensable; we retain the induction because the earlier cases are
elementary, and invoke the regular triangulation only in this residual case.)

### 7.2 The regular triangulation

Fix a **height function** $w : S \to \mathbb R$. Call an affine function $\ell$ on
$\mathbb R^k$ (i.e. $\ell = \varphi + b$ with $\varphi$ linear, $b \in \mathbb R$)
**feasible** if $\ell(v) \le w(v)$ for all $v \in S$. The **contact set** of a
feasible $\ell$ is $\sigma_\ell := \{v \in S : \ell(v) = w(v)\}$. A subset
$\sigma \subseteq S$ is a **contact set** if it equals $\sigma_\ell$ for some feasible
$\ell$. The faces of the regular triangulation are the nonempty contact sets.

**(7.2.a) Genericity.** *There is a height $w$ for which every contact set is affinely
independent.* For every affinely *dependent* subset $E \subseteq S$, fix a nontrivial
affine relation $\sum_{v \in E} c_v\,v = 0$, $\sum_v c_v = 0$, some $c_v \ne 0$. The
heights $w$ with $\sum_{v\in E} c_v\,w(v) = 0$ form a proper linear subspace of the
vector space of functions $S \to \mathbb R$. There are finitely many subsets $E$, and
a finite union of proper subspaces of a real vector space cannot be the whole space;
choose $w$ avoiding all of them. If now $\sigma_\ell$ were affinely dependent for some
feasible $\ell$, then with the chosen relation on $E := \sigma_\ell$:
$\sum_v c_v\,w(v) = \sum_v c_v\,\ell(v) = 0$ (an affine function applied to an affine
relation with total weight zero), contradicting the choice of $w$. Fix such a generic
$w$ from now on.

**(7.2.b) Downward closure (tilting).** *If $\sigma$ is a contact set (necessarily
affinely independent) and $\emptyset \ne \tau \subseteq \sigma$, then $\tau$ is a
contact set.* Let $\ell$ be feasible with contact set $\sigma$. By affine independence
of $\sigma$ there is an affine function $n$ with $n \equiv 0$ on $\tau$ and $n < 0$ on
$\sigma \smallsetminus \tau$ (prescribe values on the affinely independent $\sigma$,
as in Proposition 4.2). For sufficiently small $\varepsilon > 0$, the tilted function
$\ell + \varepsilon n$ is still feasible — on $\sigma$ because $n \le 0$ there, and
on $S \smallsetminus \sigma$ because there is positive slack $w - \ell > 0$, which
dominates $\varepsilon |n|$ for small $\varepsilon$ — and its contact set is exactly
$\tau$. (The empty set is also a contact set: take $\ell$ constant, far below
$\min_S w$; this face is discarded when the complex is formed.)

**(7.2.c) Gluing.** *For contact sets $\sigma$ (of $\ell_1$) and $\tau$ (of
$\ell_2$),*
$$ \operatorname{conv}(\sigma) \cap \operatorname{conv}(\tau) \;\subseteq\;
   \operatorname{conv}(\sigma \cap \tau). $$
Let $x$ be in the intersection; write $x = \sum_{v \in \sigma} a_v v =
\sum_{v\in\tau} b_v v$ as convex combinations. Consider the *average*
$\ell := \tfrac12(\ell_1 + \ell_2)$, feasible, with slack
$g := w - \ell \ge 0$ on $S$, vanishing exactly on $\sigma \cap \tau$ (a point where
$g=0$ must have $\ell_1 = w$ *and* $\ell_2 = w$). Integrating the slack against the
two weight systems: since $\ell_1 = w$ on $\sigma$,
$$ \sum_{v\in\sigma} a_v\, g(v) = \sum_{v \in \sigma} a_v \bigl(\ell_1(v) -
   \ell(v)\bigr) = \tfrac12\bigl(\ell_1(x) - \ell_2(x)\bigr), $$
using that affine functions pass through convex combinations; symmetrically
$\sum_{v\in\tau} b_v\,g(v) = \tfrac12(\ell_2(x) - \ell_1(x))$. Both left-hand sides
are sums of nonnegative terms and they are negatives of each other, so both vanish;
hence $a_v\,g(v) = 0$ for every $v \in \sigma$, i.e. the weights $a$ are supported on
$\{g = 0\} = \sigma\cap\tau$. Thus $x \in \operatorname{conv}(\sigma\cap\tau)$.

**(7.2.d) Covering.** *Every $x \in \operatorname{conv}(S)$ lies in
$\operatorname{conv}(\sigma_\ell)$ for some feasible $\ell$.* This has two parts.

*Attainment.* Among feasible affine functions, one maximizes the value at $x$. Lift
$S$ to $\mathbb R^{k+1}$ by $v \mapsto (v, w(v))$ and let $T^\uparrow$ be the lifted
set. The set of points of $\operatorname{conv}(T^\uparrow)$ lying over $x$ (first $k$
coordinates equal to $x$) is nonempty (lift a convex representation of $x$) and
compact, so it contains a point $p_0$ of minimal last coordinate. Consider the convex
cone
$$ \mathcal C \;:=\; \Bigl\{ \textstyle\sum_{z \in T^\uparrow} \lambda_z\,(z - p_0)
   \;:\; \lambda_z \ge 0 \Bigr\} \subseteq \mathbb R^{k+1}. $$

$\mathcal C$ is *closed*: by a conic Carathéodory argument, every element of the cone
of a finite family is a nonnegative combination supported on a *linearly independent*
subfamily (if the active generators are dependent, slide along a linear relation among
them until one more coefficient hits zero, and repeat), so $\mathcal C$ is a finite
union, over linearly independent subfamilies, of their cones, each of which is closed
(the coefficient-to-point map is an injective linear map between finite-dimensional
spaces, hence a closed embedding, and the nonnegative orthant is closed).

The downward vertical vector $-e_{k+1}$ does *not* lie in $\mathcal C$: if
$-e_{k+1} = \sum_z \lambda_z (z - p_0)$ with $\lambda \ge 0$ and total mass
$m := \sum_z \lambda_z$, then either $m = 0$, forcing all $\lambda_z = 0$ and
$-e_{k+1} = 0$, absurd; or $m > 0$, and then
$z_0 := \tfrac1m \sum_z \lambda_z z \in \operatorname{conv}(T^\uparrow)$ satisfies
$z_0 = p_0 - \tfrac1m e_{k+1}$: a point of $\operatorname{conv}(T^\uparrow)$ over $x$
with strictly smaller last coordinate than $p_0$, contradicting minimality.

By the separation theorem for a closed convex set and a point, there is a linear
functional $\Phi$ on $\mathbb R^{k+1}$ and $u \in \mathbb R$ with $\Phi < u$ on
$\mathcal C$ and $\Phi(-e_{k+1}) > u$. Since $0 \in \mathcal C$, $u > 0$; and since
$\mathcal C$ is a cone bounded above by $u$ under $\Phi$, in fact $\Phi \le 0$ on
$\mathcal C$ (a point of the cone with positive $\Phi$-value could be scaled up until
its value exceeds $u$). In particular $c := \Phi(e_{k+1}) < -u < 0$, and
$\Phi(z - p_0) \le 0$ for every lifted vertex $z$, hence — by linearity and
convexity — $\Phi \le \Phi(p_0)$ on all of $\operatorname{conv}(T^\uparrow)$.

Write $\Phi(z) = G(z_1, \dots, z_k) + c\,z_{k+1}$ with $G$ linear on $\mathbb R^k$.
Rescaling by $-1/c > 0$ and rearranging, the affine function
$\ell^\ast := -\tfrac1c\,\bigl(G - \Phi(p_0)\bigr)$ on $\mathbb R^k$ satisfies
$\ell^\ast(v) \le w(v)$ for every $v \in S$ (apply $\Phi \le \Phi(p_0)$ at the lifted
vertex $(v, w(v))$) and $\ell^\ast(x) =$ (last coordinate of $p_0$) (apply it at
$p_0$, whose first $k$ coordinates are $x$). Moreover *every* feasible $\ell$
satisfies $\ell(x) \le$ (last coordinate of $p_0$): for any convex representation
$x = \sum_v \mu_v v$ with the $v$ in $S$, feasibility gives
$\ell(x) = \sum_v \mu_v \ell(v) \le \sum_v \mu_v w(v)$; the sums
$\sum_v \mu_v w(v)$, over all such representations, are exactly the last coordinates
of the points of $\operatorname{conv}(T^\uparrow)$ over $x$, and the minimum of those
is the last coordinate of $p_0$. So $\ell^\ast$ is optimal.

*Optimal implies covering.* Let $\ell$ be feasible and maximize the value at $x$;
suppose toward a contradiction $x \notin \operatorname{conv}(\sigma_\ell)$. Separate:
there is a linear $\psi$ and $u \in \mathbb R$ with $\psi < u$ on
$\operatorname{conv}(\sigma_\ell)$ and $\psi(x) > u$. For small $s > 0$, the tilted
function $\ell + s(\psi - u)$ is still feasible — on $\sigma_\ell$ because
$\psi - u < 0$ there, and off $\sigma_\ell$ because of positive slack — and its
value at $x$ is $\ell(x) + s(\psi(x) - u) > \ell(x)$, contradicting optimality.

**(7.2.e) Assembly.** The nonempty contact sets of the generic $w$ form a simplicial
complex — affine independence by (a), downward closure by (b), gluing by (c) — with
finitely many faces (all are subsets of $S$), and underlying space
$\operatorname{conv}(S)$: each $\operatorname{conv}(\sigma_\ell) \subseteq
\operatorname{conv}(S)$, and conversely by (d). This is the required subdivision,
completing Case 4 and Theorem 7.1. $\blacksquare$

## 8. Barycentric subdivision and mesh control

Let $K$ be a finite geometric simplicial complex in $\mathbb R^k$. For a nonempty
finite $\sigma$, write $b(\sigma)$ for its **centroid** (average of its elements).

**Definition 8.1.** The **barycentric subdivision** $K'$ of $K$ has as faces the sets
$$ \{\,b(\sigma) : \sigma \in \mathrm{ch}\,\}, \qquad \mathrm{ch} \text{ a nonempty
   chain (under $\subseteq$) of faces of } K. $$

**Lemma 8.2** (centroids of a chain are affinely independent)**.** *If
$c_0 \subsetneq c_1 \subsetneq \dots \subsetneq c_n$ are nonempty subsets of an
affinely independent finite set $t$, then $b(c_0), \dots, b(c_n)$ are affinely
independent.*

*Proof.* Suppose $\sum_i \lambda_i\, b(c_i) = 0$ with $\sum_i \lambda_i = 0$; we show
all $\lambda_i = 0$. Expanding each centroid, the left side is a combination of the
points of $t$ with coefficient at $u \in t$ equal to
$a(u) := \sum_{i:\, u \in c_i} \lambda_i / |c_i|$; the total $\sum_{u} a(u) =
\sum_i \lambda_i = 0$, so affine independence of $t$ forces $a(u) = 0$ for every $u$.
If some $\lambda_i \ne 0$, take $i_0$ maximal with $\lambda_{i_0} \ne 0$ and pick a
vertex $u \in c_{i_0}$ not in $c_{i_0 - 1}$ (strictness of the chain; for $i_0 = 0$
any $u \in c_0$). Then $u \notin c_j$ for all $j < i_0$ (the chain is increasing), so
$a(u) = \sum_{j \ge i_0,\, u \in c_j} \lambda_j / |c_j| = \lambda_{i_0}/|c_{i_0}|
\ne 0$ (terms with $j > i_0$ vanish by maximality), a contradiction. $\blacksquare$

In particular the faces of $K'$ are affinely independent (a chain in a complex is a
chain of subsets of its greatest member, which is a face of $K$, hence affinely
independent). Also, *the centroid map is injective on the faces of $K$* (if
$b(\sigma) = b(\tau)$, then this common point lies in
$\operatorname{conv}(\sigma)\cap\operatorname{conv}(\tau) \subseteq
\operatorname{conv}(\sigma\cap\tau)$; expressing the centroid of $\sigma$ — whose
$\sigma$-barycentric weights are all $1/|\sigma|$, in particular positive — as a
combination supported on $\sigma \cap \tau$ forces, by uniqueness of barycentric
coordinates, $\sigma \subseteq \tau$; symmetrically $\tau \subseteq \sigma$). Hence a
nonempty subset of a face of $K'$ is the centroid image of a nonempty subchain, so the
faces of $K'$ are downward closed.

The gluing axiom for $K'$ rests on the following recovery principle.

**Lemma 8.3.0** (superlevel-set recovery)**.** *Let $\mathrm{ch}$ be a chain of
nonempty subsets of a finite set $M$, with nonnegative weights $\lambda(\sigma)$,
$\sigma \in \mathrm{ch}$, and define $a : M \to [0,\infty)$ by
$a(u) := \sum_{\sigma \in \mathrm{ch},\, \sigma \ni u} \lambda(\sigma)/|\sigma|$. Then
the positively weighted members of $\mathrm{ch}$ are recoverable from the function
$a$ alone:*
$$ \{\sigma \in \mathrm{ch} : \lambda(\sigma) > 0\} \;=\;
   \bigl\{\, \{u \in M : a(v) \le a(u)\} \;:\; v \in M,\ a(v) > 0 \,\bigr\}. $$

*Proof.* Because $\mathrm{ch}$ is a chain, for each $u$ the collection
$\mathrm{ch}(u) := \{\tau \in \mathrm{ch} : u \in \tau\}$ is upward closed in
$\mathrm{ch}$: if $u \in \tau \subseteq \tau'$ then $u \in \tau'$.

($\subseteq$) Let $\sigma \in \mathrm{ch}$ with $\lambda(\sigma) > 0$, and pick
$v \in \sigma$ minimizing $a$ on $\sigma$; then $a(v) \ge \lambda(\sigma)/|\sigma| >
0$. We claim $\sigma = \{u \in M : a(v) \le a(u)\}$. For $u \in \sigma$:
$a(u) \ge a(v)$ by the choice of $v$. For $u \in M \smallsetminus \sigma$: every
$\tau \in \mathrm{ch}(u)$ is comparable with $\sigma$ and is not contained in $\sigma$
(it contains $u$), so $\sigma \subseteq \tau$ and hence $v \in \tau$; thus
$\mathrm{ch}(u) \subseteq \mathrm{ch}(v)$, and moreover $\sigma \in \mathrm{ch}(v)
\smallsetminus \mathrm{ch}(u)$, so
$$ a(v) - a(u) \;=\; \sum_{\tau \in \mathrm{ch}(v)\smallsetminus\mathrm{ch}(u)}
   \lambda(\tau)/|\tau| \;\ge\; \lambda(\sigma)/|\sigma| \;>\; 0, $$
i.e. $u$ is not in the superlevel set.

($\supseteq$) Let $v \in M$ with $a(v) > 0$. Some positively weighted member contains
$v$; let $\sigma_0$ be the smallest such (they are totally ordered). We claim
$\{u \in M : a(v) \le a(u)\} = \sigma_0$. For $u \in \sigma_0$: every positively
weighted $\tau \ni v$ contains $\sigma_0$ (comparability plus minimality), hence
contains $u$; so every positively weighted term of $a(v)$ appears in $a(u)$ (and
zero-weight terms contribute nothing), giving $a(u) \ge a(v)$. For
$u \notin \sigma_0$: every positively weighted $\tau \ni u$ strictly contains
$\sigma_0$ (comparability; containment in $\sigma_0$ is impossible as $u \notin
\sigma_0$), hence contains $v$; so, as before,
$a(v) - a(u) \ge \lambda(\sigma_0)/|\sigma_0| > 0$. $\blacksquare$

**Lemma 8.3** (gluing for $K'$)**.** *For two nonempty chains $\mathrm{ch}_1,
\mathrm{ch}_2$ of faces of $K$, with $s_i := \{b(\sigma) : \sigma \in
\mathrm{ch}_i\}$,*
$$ \operatorname{conv}(s_1) \cap \operatorname{conv}(s_2) \subseteq
   \operatorname{conv}(s_1 \cap s_2). $$

*Proof.* Let $x$ be in the intersection, and let $M_i := \max \mathrm{ch}_i$ (a
finite chain has a greatest element). Since every member of $\mathrm{ch}_i$ is
$\subseteq M_i$, all centroids of $\mathrm{ch}_i$ lie in $\operatorname{conv}(M_i)$,
so $x \in \operatorname{conv}(M_1) \cap \operatorname{conv}(M_2) \subseteq
\operatorname{conv}(M_1 \cap M_2)$ (gluing in $K$). Write $x$ with weights
$w_i \ge 0$ (summing to 1) on the centroids of $\mathrm{ch}_i$, and expand into
coordinates on the vertex set $M_i$: the coefficient of the vertex $u \in M_i$ is
$$ a_i(u) \;=\; \sum_{\sigma \in \mathrm{ch}_i,\; u \in \sigma}
   w_i(\sigma)/|\sigma|. $$
By uniqueness of affine coordinates on the affinely independent $M_i$, and since $x$
also has a representation supported on $M_1 \cap M_2$, we get: $a_1 = a_2$ on
$M_1 \cap M_2$, and $a_i = 0$ on $M_i \smallsetminus (M_1 \cap M_2)$. Write $a$ for
the common function.

Now apply Lemma 8.3.0 to each chain. For $v$ with $a(v) > 0$ we have
$v \in M_1 \cap M_2$ (as $a$ vanishes elsewhere), and the two superlevel sets
$\{u \in M_i : a(v) \le a(u)\}$, $i = 1, 2$, coincide: any $u$ with
$a(u) \ge a(v) > 0$ lies in $M_1 \cap M_2$, so both sets equal
$\{u \in M_1 \cap M_2 : a(v) \le a(u)\}$. Hence the two recovered collections
coincide:
$$ \{\sigma \in \mathrm{ch}_1 : w_1(\sigma) > 0\} \;=\;
   \{\sigma \in \mathrm{ch}_2 : w_2(\sigma) > 0\}. $$
In particular, every centroid $b(\sigma)$ with $w_1(\sigma) > 0$ is also the centroid
of a member of $\mathrm{ch}_2$, i.e. lies in $s_1 \cap s_2$. Dropping the zero-weight
terms,
$$ x \;=\; \sum_{\sigma \in \mathrm{ch}_1,\; w_1(\sigma) > 0} w_1(\sigma)\,
   b(\sigma) \;\in\; \operatorname{conv}(s_1 \cap s_2). \qquad \blacksquare $$

**Lemma 8.4** (same underlying space)**.** *$K'$ has the same underlying space as
$K$.*

*Proof.* Each face of $K'$ has its hull inside the hull of the top of its chain, so
the space of $K'$ is contained in that of $K$. Conversely let
$x \in \operatorname{conv}(\sigma)$, $\sigma$ a face of $K$, with barycentric weights
$w$. Let $t_1 < \dots < t_m$ be the distinct positive values of $w$ and
$\tau_j := \{u \in \sigma : w(u) \ge t_j\}$ the (decreasing) superlevel sets — a
chain of nonempty faces of $K$. A direct computation ("layer-cake") gives
$$ x \;=\; \sum_{j=1}^m \mu_j\, b(\tau_j), \qquad
   \mu_j := (t_j - t_{j-1})\,|\tau_j| \ \ (t_0 := 0), $$
with $\mu_j \ge 0$ and $\sum_j \mu_j = \sum_u w(u) = 1$. So $x$ lies in the hull of
the centroid image of this chain, a face of $K'$. $\blacksquare$

Thus $K'$ is a subdivision of the same polytope, with finitely many faces (subsets of
the finite set of centroids). Iterating, write $K^{(r)}$ for the $r$-fold barycentric
subdivision.

**Theorem 8.5** (mesh)**.** *Say a subdivision has mesh $\le M$ if any two vertices of
a common face are within distance $M$. If $K$ has mesh $\le M$ then $K'$ has mesh
$\le \tfrac{k}{k+1} M$. Consequently, for every $\varepsilon > 0$ there is $r$ with
$K^{(r)}$ of mesh $\le \varepsilon$.*

*Proof.* First, the centroid of a finite set $s$ of diameter $\le D$ is within
$(1 - 1/|s|)\,D$ of each point $x \in s$: the average of the vectors $y - x$,
$y \in s$, has norm at most $\tfrac{1}{|s|}(|s|-1)D$ (the term $y = x$ vanishes). By
convexity of the distance function, the same bound holds for every point of
$\operatorname{conv}(s)$, not just of $s$. Now two vertices of a face of $K'$ are
centroids $b(\tau_a), b(\tau_b)$ with (say) $\tau_a \subseteq \tau_b$, both faces of
$K$; then $b(\tau_a) \in \operatorname{conv}(\tau_b)$, and the bound above (with
$s = \tau_b$, $D = M$) gives
$\|b(\tau_b) - b(\tau_a)\| \le (1 - 1/|\tau_b|)\,M \le \tfrac{k}{k+1}M$, since faces
in $\mathbb R^k$ have at most $k+1$ vertices (affine independence). Every subdivision
has *some* finite mesh bound (finitely many vertices), and $(k/(k+1))^r \to 0$, so
iterating drives the mesh below any $\varepsilon$. $\blacksquare$

**Lemma 8.6** (refinement)**.** *Every face of $K'$ lies in the closed cell of a
single face of $K$; iterating, every face of $K^{(r)}$ lies in the closed cell of a
single face of $K$.* (Immediate: the greatest member of the defining chain contains
every member, so all the centroids lie in its closed cell. Used in Step 5.4.)
$\blacksquare$

This completes Theorem A in full.

## 9. The bi-Lipschitz case

Now $X, T$ are metric spaces, $X$ compact, with the hypotheses of Theorem B: each
slice $f(p,\cdot)$ is a homeomorphism $\mathrm{slice}(p) : X \to T$; $f$ is jointly
$L$-Lipschitz for the max-metric on $P \times X$; and every $\mathrm{slice}(p)^{-1}$
is $L$-Lipschitz. Note two consequences used repeatedly: each $\mathrm{slice}(p)$ is
$L$-Lipschitz (freeze the first argument of $f$), and
$$ d\bigl(\mathrm{slice}(p)(x), \mathrm{slice}(p')(x)\bigr) \;\le\; L\, d(p,p')
   \quad \text{for all } x $$
(freeze the second argument; both are instances of joint Lipschitzness under the
max-metric).

### 9.1 Reduction, again

As in Step 2, we seek a continuous reparametrization $u$ with properties (i)–(iii) of
Proposition 2.1, now together with homeomorphisms $\mathrm{Slice}(t,p) : X \to T$
satisfying $f(u(t,p,x),x) = \mathrm{Slice}(t,p)(x)$, all of them and all their
inverses $L'$-Lipschitz for a single $L'$. Setting $F(t,p,x) := f(u(t,p,x),x)$ then
yields conclusions (1)–(7) of Theorem B: (1), (3), (4), (5) exactly as in Proposition
2.1, and (2), (6), (7) verbatim from the properties of $\mathrm{Slice}$.

Again split on $N$, the number of active indices.

**Easy regime ($N \le k$).** Take $u(t,p,x) := p$, the identity reparametrization,
and $\mathrm{Slice}(t,p) := \mathrm{slice}(p)$. Properties (i), (iii) and the slice
identity are trivial; the slices are $L$-bi-Lipschitz homeomorphisms by hypothesis.
For adaptation, take any subdivision (Theorem 7.1) and, on every facet, the
exceptional set $A :=$ the active indices, $|A| = N \le k$; the sets
$\{U_\alpha\}_{\alpha \in A}$ **cover $X$**: at every $x$,
$\sum_\alpha r_\alpha(x) = 1$ forces some active $\alpha$ with $r_\alpha(x) \ne 0$,
and then $x \in \operatorname{supp}(r_\alpha) \subseteq U_\alpha$. So there are no
points $x \notin \bigcup_{\alpha \in A} U_\alpha$ at all, and the support condition
holds vacuously.

**Main regime ($N > k$).** If $X = \emptyset$, the identity reparametrization again
works (every condition quantifying over $x \in X$, including adaptation with
$A = \emptyset$, is vacuous, and the slice conditions hold as in the easy regime).
Assume $X \ne \emptyset$. We may also assume $L > 0$: if $L = 0$ then either
$P = \emptyset$, in which case every conclusion quantifying over $p \in P$ is vacuous
(with the subdivision of the empty polytope from Theorem 7.1), or $f$ is constant and
some $\mathrm{slice}(p)$ is a constant homeomorphism, forcing $X$ and $T$ to be single
points, and everything is trivial. The construction upgrades Steps 3–5 in three ways,
described in 9.2–9.4, and adds the fixed-point analysis 9.5.

### 9.2 A Lipschitz partition of unity

The given $r_\alpha$ are merely continuous, but the coming estimate (9.4) needs
weights that are Lipschitz in $x$. We build our own.

First trim the cover: let $U^\flat_\alpha := U_\alpha$ if $r_\alpha \not\equiv 0$ and
$U^\flat_\alpha := \emptyset$ otherwise. The $U^\flat_\alpha$ still cover $X$ (as in
the easy regime, every $x$ has an active $\alpha$ with $r_\alpha(x) \ne 0$, and then
$x \in U^\flat_\alpha$).

**Proposition 9.2.1.** *Let $X$ be a compact metric space and $\{V_\alpha\}$ an open
cover. Then there are a finite index set $A_0$, functions
$\varpi_\alpha : X \to [0,\infty)$, and a constant $M$, such that: each
$\varpi_\alpha$ is $M$-Lipschitz and nonnegative; $\varpi_\alpha \equiv 0$ for
$\alpha \notin A_0$; $\sum_{\alpha \in A_0} \varpi_\alpha \equiv 1$; and
$\varpi_\alpha = 0$ outside $V_\alpha$ for every $\alpha$.*

*Proof.* If $X = \emptyset$ there is nothing to prove. If some $V_{\alpha_0} = X$,
take $\varpi_{\alpha_0} \equiv 1$ and all others $0$. Otherwise every complement
$V_\alpha^{\mathrm c}$ is nonempty and closed. By compactness choose a finite
subcover, indexed by $A_0$. For $\alpha \in A_0$ let
$\varphi_\alpha(x) := \operatorname{dist}(x, V_\alpha^{\mathrm c})$: nonnegative,
$1$-Lipschitz, vanishing exactly off $V_\alpha$ (the complement is closed), and
positive on $V_\alpha$. The sum $\Sigma := \sum_{\alpha \in A_0}\varphi_\alpha$ is
continuous and everywhere positive (each point is in some $V_\alpha$,
$\alpha \in A_0$), hence on the compact $X$ bounded below by some $m > 0$ and above
by some $B$. Set $\varpi_\alpha := \varphi_\alpha / \Sigma$ for $\alpha \in A_0$ (and
$0$ otherwise). These are nonnegative, sum to $1$, vanish off $V_\alpha$, and are
Lipschitz: a quotient of a bounded Lipschitz function by a Lipschitz function bounded
below is Lipschitz, with constant expressible in terms of the Lipschitz constants,
$B$ and $m$ (numerator:
$|\varphi(x)\Sigma(y) - \varphi(y)\Sigma(x)| \le (B + B\,|A_0|)\, d(x,y)$ by adding
and subtracting $\varphi(y)\Sigma(y)$; denominator $\ge m^2$). $\blacksquare$

Apply this to $\{U^\flat_\alpha\}$, obtaining a finite set $A_0$ of indices, weights
$\varpi_\alpha$, and a Lipschitz constant $M$. By construction,
$\varpi_\alpha \equiv 0$ whenever $r_\alpha \equiv 0$ (its trimmed set is empty), and
$\varpi_\alpha = 0$ outside $U_\alpha$.

### 9.3 A near-identity handle family

**Proposition 9.3.1.** *For every $\delta > 0$ there is a handle family
$(K, \{g_\alpha\})$ as in Definition 3.0 with the additional property that every
handle with $r_\alpha \not\equiv 0$ moves points by at most $\delta$:
$\|g_\alpha(p) - p\| \le \delta$ for all $p \in P$.*

*Proof.* Rerun the quantile construction of Step 5 with two supplements. For the
coarse subdivision, first refine an arbitrary subdivision barycentrically until its
mesh is $\le \delta/2$ (Theorem 8.5) and use *that* as $T_0$; and choose the fineness
parameter $\varepsilon$ of Step 5.4 to additionally satisfy $\varepsilon \le
\delta/2$, so that the final complex $K$ also has mesh $\le \delta/2$. The labelling
family is admissible exactly as before. There is now a fourth property:

  (L4) *for every active $\alpha$ and every vertex $q$ of $K$,
  $\|\ell_\alpha(q) - q\| \le \delta/2$.*

Indeed $\ell_\alpha(q)$ is a vertex of the coarse carrier face $\mathrm{cf}(q)$ of
$T_0$, whose closed cell contains $q$; a vertex of a face is within the mesh bound of
every point of that face's closed cell (average the vertex-to-vertex bounds over a
convex representation), and $T_0$ has mesh $\le \delta/2$.

Now realize (Proposition 4.3) and check the displacement bound: given $p \in P$, pick
a face $s$ of $K$ with $p \in \operatorname{conv}(s)$. Every vertex $q \in s$ is
within $\delta/2$ of $p$ (mesh of $K$, plus the vertex-to-cell bound again), and by
(L4) its label is within $\delta/2$ of $q$, hence within $\delta$ of $p$. So the set
$\ell_\alpha(s)$ lies in the closed $\delta$-ball around $p$, which is convex; the
carrier-hull property then puts
$g_\alpha(p) \in \operatorname{conv}(\ell_\alpha(s))$ inside that ball, i.e.
$\|g_\alpha(p) - p\| \le \delta$. $\blacksquare$

### 9.4 The reparametrization and its Lipschitz-in-$x$ bound

Let $c := |A_0| \cdot M$ and choose
$$ \delta \;:=\; \frac{1}{L^2 c + 1}, \qquad\text{so that}\qquad
   L^2 \cdot (c\,\delta) \;<\; 1. $$
Let $(K, \{g^0_\alpha\})$ be a $\delta$-near-identity handle family (Proposition
9.3.1), and adjust the inactive handles:
$$ g_\alpha := \begin{cases} g^0_\alpha & r_\alpha \not\equiv 0,\\
   \mathrm{id}_P & r_\alpha \equiv 0. \end{cases} $$
(The identity moves nothing, so the displacement bound $\|g_\alpha(p) - p\| \le
\delta$ now holds for *all* $\alpha$, which is what the estimate below needs.) Define
$$ u(t,p,x) \;:=\; (1-t)\,p \;+\; t \sum_{\alpha \in A_0} \varpi_\alpha(x)\,
   g_\alpha(p). $$

The pair $(K, \{g_\alpha\})$ need no longer satisfy Definition 3.0(b) literally (the
identity is not constant on cells), so we re-verify the three properties of
Proposition 2.1 directly, following the proof of Proposition 3.2 with the finite
Lipschitz weights $\varpi_\alpha$ in place of $r_\alpha$; the patch each time is that
$\varpi_\alpha \equiv 0$ whenever $r_\alpha \equiv 0$:

* $u$ is a continuous map into $P$ (finite convex combinations; convexity of $P$),
  with $u(0,\cdot,\cdot) = \mathrm{id}$ — property (i).
* Face preservation, property (iii): every $\alpha \in A_0$ has $g_\alpha$ preserving
  each boundary subpolyhedron — by handle-family property (a) if
  $r_\alpha \not\equiv 0$, trivially if $g_\alpha = \mathrm{id}$ — so the convexity
  argument of Proposition 3.2(iii) applies verbatim.
* Adaptation at time $1$, property (ii): on a facet $D$ of $K$ with exceptional set
  $A$ (from the handle family, $|A| \le k$), let
  $x \notin \bigcup_{\alpha \in A} U_\alpha$ and compare
  $\sum_{\alpha \in A_0} \varpi_\alpha(x) g_\alpha(p)$ termwise over
  $p \in \operatorname{conv}(D)$: for $\alpha \in A$, $\varpi_\alpha(x) = 0$
  (subordination of $\varpi$ to $U$); for $\alpha \notin A$, either
  $r_\alpha \equiv 0$, in which case $\varpi_\alpha \equiv 0$ and the term vanishes,
  or $g_\alpha = g^0_\alpha$ is constant on the cell.

**Lemma 9.4.1** (small Lipschitz constant in $x$)**.** *For fixed $(t,p)$,*
$$ \|u(t,p,x) - u(t,p,y)\| \;\le\; \underbrace{c\,\delta}_{=:\,L_g}\; d(x,y). $$

*Proof.* The difference is
$t\sum_{\alpha\in A_0}(\varpi_\alpha(x) - \varpi_\alpha(y))\,g_\alpha(p)$. Since both
weight systems sum to $1$,
$\sum_\alpha (\varpi_\alpha(x) - \varpi_\alpha(y)) = 0$, so we may subtract the
constant $p$ from each $g_\alpha(p)$:
$$ u(t,p,x) - u(t,p,y) = t\sum_{\alpha \in A_0} \bigl(\varpi_\alpha(x) -
   \varpi_\alpha(y)\bigr)\,\bigl(g_\alpha(p) - p\bigr). $$
Each factor $|\varpi_\alpha(x) - \varpi_\alpha(y)| \le M\,d(x,y)$, each
$\|g_\alpha(p) - p\| \le \delta$, and $|t| \le 1$; summing the $|A_0|$ terms gives
the bound. $\blacksquare$

By the choice of $\delta$, $L^2 L_g < 1$.

### 9.5 Slices are bi-Lipschitz homeomorphisms

Fix $(t,p)$ and let $g(x) := u(t,p,x)$, an $L_g$-Lipschitz map $X \to P$. The
time-$t$ slice of the homotopy is
$$ \Phi(x) \;:=\; f\bigl(g(x), x\bigr) \;=\; \mathrm{slice}(g(x))(x). $$

**Proposition 9.5.1.** *Since $L^2 L_g < 1$ (and $L > 0$), the map $\Phi$ is a
homeomorphism $X \to T$; moreover $\Phi$ is $L(1 + L_g)$-Lipschitz and $\Phi^{-1}$ is
$\bigl(L / (1 - L^2 L_g)\bigr)$-Lipschitz.*

*Proof.* *Upper bound.* For $x, y$:
$$ d(\Phi x, \Phi y) \le d\bigl(\mathrm{slice}(g x)(x), \mathrm{slice}(g
   x)(y)\bigr) + d\bigl(\mathrm{slice}(g x)(y), \mathrm{slice}(g y)(y)\bigr)
   \le L\,d(x,y) + L\,\|g x - g y\| \le L(1 + L_g)\,d(x,y). $$
In particular $\Phi$ is continuous.

*Lower bound.* Since $\mathrm{slice}(gy)^{-1}$ is $L$-Lipschitz,
$d(\mathrm{slice}(gy)(x), \mathrm{slice}(gy)(y)) \ge \tfrac1L d(x,y)$. Hence
$$ d(\Phi x, \Phi y) \;\ge\; d\bigl(\mathrm{slice}(g y)(x), \mathrm{slice}(g
   y)(y)\bigr) - d\bigl(\mathrm{slice}(g x)(x), \mathrm{slice}(g y)(x)\bigr)
   \;\ge\; \Bigl(\tfrac1L - L\,L_g\Bigr)\, d(x,y), $$
and $\tfrac1L - L L_g = \tfrac{1 - L^2 L_g}{L} > 0$. In particular $\Phi$ is
injective.

*Surjectivity (Banach fixed point).* We may assume $X \ne \emptyset$ (the empty case
was dispatched in 9.1). Fix a target $\tau \in T$ and consider
$\Psi(x) := \mathrm{slice}(g(x))^{-1}(\tau)$, a self-map of $X$. It is a contraction:
$$ d(\Psi x, \Psi y) = d\bigl(\mathrm{slice}(gx)^{-1}\tau,\,
   \mathrm{slice}(gy)^{-1}\tau\bigr)
   \le L\, d\bigl(\tau,\, \mathrm{slice}(gx)\bigl(\mathrm{slice}(gy)^{-1}
   \tau\bigr)\bigr) $$
(rewrite $\tau = \mathrm{slice}(gy)\bigl(\mathrm{slice}(gy)^{-1}\tau\bigr)$ and apply
the $L$-Lipschitz map $\mathrm{slice}(gx)^{-1}$), and the remaining distance is
$d(\mathrm{slice}(gy)(z), \mathrm{slice}(gx)(z))$ at the point
$z := \mathrm{slice}(gy)^{-1}\tau$, which is
$\le L\,\|gx - gy\| \le L\,L_g\,d(x,y)$. Altogether
$d(\Psi x, \Psi y) \le L^2 L_g\, d(x,y)$ with $L^2 L_g < 1$. The compact metric space
$X$ is complete, so $\Psi$ has a fixed point $x^\ast$:
$\mathrm{slice}(g(x^\ast))^{-1}(\tau) = x^\ast$, i.e. $\Phi(x^\ast) = \tau$.

So $\Phi$ is a continuous bijection from a compact space to a Hausdorff (metric)
space, hence a homeomorphism. The Lipschitz bound for $\Phi^{-1}$ follows from the
lower bound: $d(\Phi^{-1}a, \Phi^{-1}b) \le \tfrac{L}{1 - L^2 L_g}\, d(a,b)$.
$\blacksquare$

Setting
$$ L' \;:=\; L(1 + L_g) \;+\; \frac{L}{1 - L^2 L_g}, $$
a single constant independent of $(t,p)$, every slice $\mathrm{Slice}(t,p) := \Phi$
(for the parameters $(t,p)$) and its inverse is $L'$-Lipschitz. Together with the
properties of $u$ from 9.4 and the reduction 9.1, this proves Theorem B.
$\blacksquare$

## 10. Remarks on the statement

* The original lemma's finiteness convention ("since $X$ is compact, we will further
  assume $r_\alpha = 0$ for all but finitely many $\alpha$") appears here as a lemma
  (Proposition 3.1), not an assumption.
* The original clause 2 ("we can decompose $P = \cup_i D_i$ so that the restrictions
  to $D_i \times X$ are adapted") is realized with the $D_i$ the closed top cells of
  a genuine polyhedral subdivision of $P$ — the stronger form needed for the
  chain-level applications, where adjacent cells share faces with cancelling
  orientations.
* Of the original clause 4, the bi-Lipschitz instance is proved (Theorem B); the
  smooth (immersion/diffeomorphism) and PL instances are not treated. "Lipschitz
  family of bi-Lipschitz homeomorphisms" is made precise as: jointly Lipschitz $f$,
  slices given as homeomorphisms, inverses uniformly Lipschitz.
* The role of the original general-position argument (the explicit handle formula and
  the count "a $k$-parameter family generically meets at most $k$ walls") is played
  by the quantile labelling of Step 5, whose threshold-separation-versus-oscillation
  count (Step 5.4, (L3)) is the precise general-position mechanism; the original
  boundary-fixing requirements correspond to the face-respecting property (L2)
  together with Lemma 4.1.
