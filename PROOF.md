# Continuous monotone selections and dimension zero: the proof

## 0. Definitions and results

All spaces are Hausdorff. `F(X)` is the family of nonempty closed subsets of `X` with the Vietoris
topology. Its subbase consists of the sets `{S : S ⊆ U}` and `{S : S ∩ U ≠ ∅}`, `U` open in `X`. A
*selection* for `F(X)` is a map `f : F(X) → X` with `f(S) ∈ S`. It is *monotone* if `f(S) = f(T)` for all
`S ⊆ T` in `F(X)` with `f(T) ∈ S`. A monotone selection need not be continuous, see Gutev [G26, after
Proposition 2.2].

* `ind X = 0` ("zero-dimensional") means: `X` has a base of clopen sets.
* `X` is *strongly zero-dimensional* if any two disjoint closed sets can be separated by a clopen set. For
  metrizable `X` this is covering dimension zero, `dim X = 0`, and it is the same as: every open cover of
  `X` has a refinement that is a partition of `X` into clopen sets.

There are complete metric spaces with `ind X = 0 < dim X` (Roy 1962, Kulesza 1990, Ostaszewski 1990).

* A *monotone order* on `X` is a linear order `<` such that all rays `(←, a)`, `(a, →)` are open in `X`
  and every nonempty closed subset of `X` has a least element.

A space with a monotone order is called *Sorgenfrey well-orderable* by Gutev and Nogura [GN01] and
*topologically weakly well-orderable* by Gutev [G26]. (The definition in [GN01] is formulated differently.
Lemma 2 shows that it means the same.)

**The question.** V. Gutev and T. Nogura ask [GN04, Problem 6.2], [GN07, Question 15], see also [RS,
Problem 5.10]: is there a (completely) metrizable space `X` with `ind X = 0`, `dim X ≠ 0` and a continuous
selection for `F(X)`?

**Theorem 1.** For a nonempty metrizable space `X` the following are equivalent.

1. `ind X = 0`, and `X` has a monotone order.

2. `ind X = 0`, and `F(X)` has a continuous monotone selection.

3. `X` is completely metrizable and `dim X = 0`.

4. `X` is homeomorphic to a closed subspace of `D^ℕ` for some discrete space `D`.

New, as far as we know, is that 1 and 2 imply `dim X = 0`. The rest is known, see Section 6, but we prove
everything.

**Corollary 2.** For monotone selections the question of Gutev and Nogura has the answer "no": if `X` is
metrizable, `ind X = 0` and `F(X)` has a continuous monotone selection, then `dim X = 0`.

**Corollary 3.** Let `X` be a nonempty completely metrizable space with `ind X = 0`. Then `X` is
Sorgenfrey well-orderable if and only if `dim X = 0`.

Corollary 3 connects two questions of [GN07]; both are answered in
https://github.com/m5991/closed-set-selection-positive-dimension (30 December 2026). Question 9 there (Problem 388 in the numbering of the
book) asks: if `F(X)` has a continuous selection, is `X` Sorgenfrey well-orderable? A metrizable space
with a continuous selection for `F(X)` is completely metrizable, by a theorem of van Mill, Pelant and Pol
[MPP]. So **for metrizable spaces with `ind X = 0` the two questions are the same question:** all such
spaces with a continuous selection for `F(X)` are Sorgenfrey well-orderable if and only if all of them
have `dim X = 0`.

## 1. Monotone selections and monotone orders

This section is known (Michael [M], Gutev and Nogura [GN01], Gutev [G26, Section 2]).

**Lemma 1.** (a) If `X` has a monotone order, then `f(S) = min S` is a continuous monotone selection for
`F(X)`. (b) If `f` is a continuous monotone selection for `F(X)`, then

> `x ≤ y` if and only if `f({x, y}) = x`

defines a monotone order on `X`, and `f(S)` is the least element of `S`.

*Proof.* (a) Monotonicity is clear. Let `m = min S` and let `U` be an open set that contains `m`. Suppose
first that `S \ U` is not empty and let `m'` be its least element. Then `m < m'`. If there is a point `c`
with `m < c < m'`, put `A = (←, c)` and `B = (c, →)`, otherwise `A = (←, m')` and `B = (m, →)`. In both
cases `A` and `B` are open, `m ∈ A`, `S \ U ⊆ B`, and every point of `A` is smaller than every point of
`B`. If `S ⊆ U`, put `A = X` and `B = ∅`. The sets `T ∈ F(X)` with `T ⊆ U ∪ B` and `T ∩ U ∩ A ≠ ∅` form a
neighbourhood of `S` in `F(X)`. For such `T` the point `min T` is not larger than some point of `A`, so it
is not in `B`, so it is in `U`.

(b) If `y ∈ S` and `f(S) = x`, then `f({x, y}) = x`, because `f` is monotone. So `f(S) ≤ y` for every `y ∈
S`. The relation is reflexive and antisymmetric, and any two points are comparable. Let `x ≤ y ≤ z` and
let `m` be the value of `f` at `{x, y, z}`. Then `m ≤ x`, `m ≤ y` and `m ≤ z`. If `m = x`, then `x ≤ z`.
If `m = y`, then `y ≤ x`, so `x = y ≤ z`. If `m = z`, then `z ≤ y`, so `y = z` and `x ≤ z`. The map `(x,
y) ↦ f({x, y})` is continuous on `X × X`. So `(←, a) = {y : f({a, y}) ≠ a}` and `(a, →) = {y : f({y, a}) ≠
y}` are open. ∎

In [GN01] a space `X` is called Sorgenfrey well-orderable if it has a linear order `<` such that (i) the
order topology `T_<` is contained in the topology of `X`, and every nonempty `T_<`-closed set has a least
element, and (ii) for every point `x` that is not the last one and every neighbourhood `V` of `x` in `X`
there is `y > x` with `[x, y) ⊆ V`.

**Lemma 2.** A linear order on `X` satisfies (i) and (ii) if and only if it is a monotone order. (See
[G26, Theorem 2.4].)

*Proof.* Let `<` be a monotone order. Then (i) holds, because `T_<`-closed sets are closed in `X`. Let `x`
and `V` be as in (ii), `V` open. If `[x, →) \ V` is empty, every `y > x` satisfies `[x, y) ⊆ V`. Otherwise
its least element `y` does. Conversely, let (i) and (ii) hold, let `S` be nonempty and closed in `X`, and
let `m` be the least element of the `T_<`-closure of `S`. Suppose that `m ∉ S`. Then `m` is not the last
point of `X`, since `S` contains larger points. By (ii) there is `y > m` such that `[m, y)` does not meet
`S`. So the `T_<`-neighbourhood `(←, y)` of `m` does not meet `S`, a contradiction. So `m` is the least
element of `S`. ∎

## 2. A monotone order gives dimension zero

In this section `X` is a metrizable space with `ind X = 0`, `dist` is a metric for `X`, and `<` is a
monotone order on `X`. We fix an open cover `𝒰` of `X`.

A set `G ⊆ X` is called **good** if there is a family of pairwise disjoint open sets of `X`, each
contained in a member of `𝒰`, whose union contains `G`. Three simple facts:

(a) Subsets of good sets are good.

(b) If the sets `O_i` are open and pairwise disjoint, and `G_i ⊆ O_i` is good for every `i`, then `⋃ G_i`
is good. (Intersect the members of the family for `G_i` with `O_i`.)

(c) If `G` is good and `V` is a clopen set contained in a member of `𝒰`, then `G ∪ V` is good. (Remove `V`
from the members of the family for `G`, and add `V` to the family.)

A set `I ⊆ X` is an *initial segment* if `x ∈ I` and `y < x` imply `y ∈ I`.

**Lemma 3.** Let `I` be an initial segment such that `(←, x]` is good for every `x ∈ I`. Then `I` is good.

*Proof.* If `I` is empty or has a greatest element, there is nothing to prove. So let `I` have no greatest
element. Then `I` is open, being a union of open rays.

*Step 1: a function `H : I → I`.* Write `B(x, r)` for the open ball. For `e ∈ I` some ball `B(e, 2^-n)`
has a strict upper bound in `I`: there is `y ∈ I` with `e < y`, and `(←, y)` is a neighbourhood of `e`.
Let `n(e)` be the least such `n`, and choose `H(e) ∈ I` such that `z < H(e)` for all `z ∈ B(e, 2^-n(e))`.
In particular `e < H(e)`. Moreover:

> (1) For every `x ∈ I` there is `r > 0` such that `z < H(e)` for all `e ∈ I ∩ B(x, r)` and all
> `z ∈ B(x, r)`.

Indeed, let `B(x, 2^-m)` have the strict upper bound `y ∈ I`, and put `r = 2^-(m+2)`. For `e ∈ I ∩ B(x,
r)` the ball `B(e, 2^-(m+1))` is contained in `B(x, 2^-m)`, so `n(e) ≤ m + 1`. Every `z ∈ B(x, r)`
satisfies `dist(z, e) < 2^-(m+1)`, so `z ∈ B(e, 2^-n(e))` and `z < H(e)`.

*Step 2: a set `D ⊆ I`.* Let `D` be the smallest subset of `I` such that `H(D) ⊆ D`, and such that `s ∈ D`
whenever `s ∈ I` is the supremum in `X` of a subset of `D`. (The empty set is allowed. Its supremum is the
least element of `X`.) Then:

> (2) If `e, d ∈ D` and `e < d`, then `H(e) ≤ d`.

This is the usual argument from Zermelo's second proof of the well-ordering theorem. Call `d ∈ D` *normal*
if `H(e) ≤ d` for all `e ∈ D` with `e < d`.

Let `d` be normal. Then every `e ∈ D` satisfies `e ≤ d` or `H(d) ≤ e`. To see this, let `D'` be the set of
all `e ∈ D` with this property. If `e ∈ D'`, then `H(e) ∈ D'`: if `e < d`, then `H(e) ≤ d`; if `e = d`,
then `H(e) = H(d)`; if `H(d) ≤ e`, then `H(d) ≤ H(e)`. If `s ∈ I` is the supremum of `S ⊆ D'`, then either
all elements of `S` are at most `d`, and so is `s`; or some element of `S` is at least `H(d)`, and so is
`s`. So `D' = D`.

Now the set of normal elements has the two closure properties of `D`, so all elements of `D` are normal.
First, let `d` be normal, `e ∈ D` and `e < H(d)`. Then not `H(d) ≤ e`, so `e ≤ d`. If `e < d`, then `H(e)
≤ d < H(d)`; if `e = d`, then `H(e) = H(d)`. So `H(d)` is normal. Second, let `s ∈ I` be the supremum of a
set `S` of normal elements, `e ∈ D` and `e < s`. Then `e < d` for some `d ∈ S`, so `H(e) ≤ d ≤ s`. So `s`
is normal.

*Step 3: `D` is closed and discrete in `I`.* Let `x ∈ I` and let `r` be as in (1). If `B(x, r)` contained
two points `e < d` of `D`, then `d < H(e)` by (1) and `H(e) ≤ d` by (2). So:

> (3) Every `x ∈ I` has a ball `B(x, r)` that contains at most one point of `D`.

*Step 4: the intervals `[l, H(l))`, `l ∈ D`, form a partition of `I`.* Let `x ∈ I`. The set of all upper
bounds of `D ∩ (←, x]` in `X` is closed, because it is an intersection of sets `[a, →)`. It contains `x`.
So it has a least element `l ≤ x`, and `l` is the supremum of `D ∩ (←, x]`. So `l ∈ D`. If `H(l) ≤ x`,
then `H(l) ∈ D ∩ (←, x]`, so `H(l) ≤ l`, which is false. So `l ≤ x < H(l)`. If also `k ∈ D` and `k ≤ x <
H(k)`, then `k = l`: for `k < l` we would have `H(k) ≤ l ≤ x` by (2), and the same with `k` and `l`
exchanged.

By (2) no point of `D` lies in `(l, H(l))` for `l ∈ D`. So `I \ D` is the union of the open intervals `(l,
H(l))`, `l ∈ D`, which are pairwise disjoint. Each of them is contained in the good set `(←, H(l)]`. By
(a) and (b), `I \ D` is good.

*Step 5: small clopen sets around the points of `D`.* For `d ∈ D` choose by (3) a number `ρ(d) > 0` such
that `B(d, ρ(d))` contains no point of `D` except `d`. So

> (4) `dist(d, e) ≥ max(ρ(d), ρ(e))` for different `d, e ∈ D`.

Because `ind X = 0`, there is a clopen set `V_d` that contains `d` and is contained in `B(d, ρ(d)/4)` and
in a member of `𝒰`. By (4) the sets `V_d` are pairwise disjoint. Let `W` be their union. So `W` is good
and open.

Every point of `I \ W` has a neighbourhood that does not meet `W`. To see this, let `x ∈ I` and let `r` be
as in (3). Then `B(x, r/2)` meets at most one of the sets `V_d`: suppose that it meets `V_d` and `V_e`
with `d ≠ e`, and let `m = max(ρ(d), ρ(e))`. By (4) and the triangle inequality

> `m ≤ dist(d, e) < (r/2 + ρ(d)/4) + (r/2 + ρ(e)/4) ≤ r + m/2`.

So `m/4 < r/2`. Then `d` and `e` have distance less than `r/2 + m/4 < r` from `x`, which contradicts (3).
Since the one set `V_d` that may meet `B(x, r/2)` is closed, the claim follows for `x ∉ W`.

So `I \ W` is contained in the open set `X \ cl W`, which is disjoint from the open set `W`. The set `I \
W` is good because it is contained in `I \ D`. By (b), `I ⊆ W ∪ (I \ W)` is good. ∎

**Proposition 4.** `X` is good. So `dim X = 0`.

*Proof.* Let `B` be the set of all `x ∈ X` for which `(←, x]` is not good. Suppose that `B` is not empty,
and let `b` be the least element of the closure of `B`. If `x < b`, then `x ∉ B`, so `(←, x]` is good. By
Lemma 3 the initial segment `(←, b)` is good. Choose a clopen set `V` that contains `b` and is contained
in a member of `𝒰`. By (c) the set `G = (←, b) ∪ V` is good. So `G ≠ X`, because `B` is not empty. Let `y`
be the least element of the nonempty closed set `X \ G = [b, →) \ V`. Then `b < y`, and `(←, y) ⊆ G`.
Since `(←, y)` is a neighbourhood of `b`, it contains a point `x ∈ B`. But `(←, x] ⊆ (←, y) ⊆ G` is good,
a contradiction.

So `B` is empty, and Lemma 3 for `I = X` shows that `X` is good. This means that `X` is a union of
pairwise disjoint open sets, each contained in a member of `𝒰`. Since `𝒰` was an arbitrary open cover,
`dim X = 0`. ∎

## 3. Completeness

The next lemma gives the complete metric, and the embedding into `D^ℕ`, directly. That a metrizable space
with any continuous selection for `F(X)` is completely metrizable is the theorem of van Mill, Pelant and
Pol [MPP].

**Lemma 5.** Let `X` be as in Section 2. There are partitions `P_0 = {X}, P_1, P_2, …` of `X` into
nonempty clopen sets such that for every `n`

* `P_{n+1}` refines `P_n`,
* every member of `P_{n+1}` has diameter at most `2 · 2^-n`,
* if `Q ∈ P_{n+1}`, `Q' ∈ P_n` and `Q ⊆ Q'`, then some point of `Q'` is an upper bound of `Q`.

If `Q_0 ⊇ Q_1 ⊇ …` and `Q_n ∈ P_n` for all `n`, then `⋂ Q_n` is not empty.

*Proof.* Let `P_n` be given. For every point `x` let `Q'` be the member of `P_n` that contains `x`. If `x`
is the greatest element of `Q'`, put `U_x = Q' ∩ B(x, 2^-n)`. Otherwise choose `y ∈ Q'` with `x < y` and
put `U_x = Q' ∩ B(x, 2^-n) ∩ (←, y)`. By Proposition 4 the open cover `{U_x}` has a refinement `P_{n+1}`
that is a partition into clopen sets.

Now let `Q_n` be as in the last statement, and let `y_n ∈ Q_n` be an upper bound of `Q_{n+1}`. Then
`y_{n+1} ≤ y_n`, because `y_{n+1} ∈ Q_{n+1}`. Let `y` be the least element of the closure of `{y_n : n ∈
ℕ}`. We show that `y ∈ Q_n` for every `n`. The set `Q_n` is closed and contains all `y_m` with `m ≥ n`. If
`y` is not in `Q_n`, then `y` is not in the closure of `{y_m : m ≥ n}`, so `y = y_j` for some `j < n`. But
then `y_n ≤ y_j = y ≤ y_n`, so `y = y_n ∈ Q_n`. ∎

## 4. Proof of Theorem 1

1 ⇔ 2 is Lemma 1.

1 ⇒ 4. Let `P_n` be the partitions of Lemma 5, let `D` be the discrete space `⋃ P_n`, and let `e(x) ∈ D^ℕ`
be the sequence whose `n`-th term is the member of `P_n` that contains `x`. The map `e` is continuous and
injective. We show that it is closed. Let `S ⊆ X` be closed, `x_k ∈ S` and `e(x_k) → (Q_n)`. For every `n`
all but finitely many `x_k` are in `Q_n`. So `Q_0 ⊇ Q_1 ⊇ …`, and there is a point `a ∈ ⋂ Q_n`. The
diameters of the `Q_n` tend to `0`, so `x_k → a` and `a ∈ S`. So `(Q_n) = e(a) ∈ e(S)`.

4 ⇒ 3. A closed subspace of `D^ℕ` is completely metrizable. Let `A` and `B` be disjoint closed subsets of
`X ⊆ D^ℕ`. For `x ∈ X` let `N(x)` be the least `n` such that the set `C(x)` of all points of `X` with the
same first `n` coordinates as `x` misses `A` or misses `B`. The sets `C(x)` are clopen, and any two of
them are equal or disjoint: if `z ∈ C(x) ∩ C(y)` and `N(x) ≤ N(y)`, then `x` and `y` have the same first
`N(x)` coordinates, so `N(y) = N(x)` and `C(y) = C(x)`. The union of those that meet `A` is clopen,
contains `A` and misses `B`.

3 ⇒ 1 (Engelking, Heath and Michael [EHM]). Let `dist` be a complete metric for `X`. Since `dim X = 0`,
there are locally constant maps `p_n : X → X` with `dist(x, p_n(x)) < 2^-n`. Well-order the set `X`, and
put `x < y` if `p_n(x)` comes before `p_n(y)` in the well-order for the least `n` with `p_n(x) ≠ p_n(y)`.
This is a linear order, and its rays are open. Let `S` be nonempty and closed. Put `S_0 = S`, and let
`S_{n+1}` consist of the points `x ∈ S_n` for which `p_n(x)` is as early as possible in the well-order.
The sets `S_n` are nonempty, closed and decreasing, and their diameters tend to `0`. By completeness they
have a common point `s`. It is the least element of `S`: let `x ∈ S`, `x ≠ s`, and let `n` be the least
number with `p_n(x) ≠ p_n(s)`. By induction `x ∈ S_k` for all `k ≤ n`. So `p_n(s)` comes before `p_n(x)`,
and `s < x`. Finally `ind X = 0` follows from `dim X = 0`. ∎

Corollary 2 is the implication 2 ⇒ 3, and Corollary 3 is the equivalence of 1 and 3.

## 5. Remarks

1. *The least elements are needed.* A metrizable space with `ind X = 0` can have a linear order with open
rays although `dim X > 0`: see "Weak selections on metrizable spaces", Theorem 2, in the public collection
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/weak-selections-metrizable)
(27 December 2026). The space there is not complete. Its authors also remark that it does not answer the
question of Gutev and Nogura.

2. *The base of clopen sets is needed.* Kuratowski's set, the graph of a function on the Cantor set, is a
separable completely metrizable space in which any two points are separated by a clopen set. It has a
continuous monotone selection for `F(X)`, but it has no base of clopen sets, so `dim X > 0`; see
[closed-set-selection-extension](https://github.com/m5991/closed-set-selection-extension).

3. *What is missing for the full question.* A continuous selection `f` that is not monotone gives no
linear order, and `f` may be circular on sets with three points. In Lemma 3 we used that the closed sets
`[x, →)`, `x ∈ I`, form a decreasing chain whose complements have at most one boundary point. For general
`f` such chains can be continued through limits of increasing closed sets, but at limits of decreasing
ones the boundary can be large. We do not know how to deal with this.

## 6. What was known

* Lemma 1 is due to E. Michael [M, Lemma 7.5.1] in one direction and to Gutev and Nogura [GN01] in the
  other. For the role of continuity see [G26, Proposition 2.2 and Theorem 2.3].

* The equivalence of 3 and 4 is classical, and 3 ⇒ 1 is due to Engelking, Heath and Michael [EHM]; see
  also Choban [C]. That a continuous selection for `F(X)` implies complete metrizability is [MPP].

* Some cases of 1 ⇒ `dim X = 0` were known. If the topology of `X` has a base of order-convex sets for the
  monotone order (so that `X` is suborderable), this follows from the theorem that a metrizable
  suborderable space with `ind X = 0` has `dim X = 0`, due to H. Herrlich (1965), see also S. Purisch
  (1977). For scattered metrizable spaces `dim X = 0` always holds (R. Telgársky 1968). For locally
  compact spaces see Gutev, *Orderability in the presence of local compactness*, J. Math. Soc. Japan 60
  (2008).

* Gutev and Nogura, *Set-maximal selections*, Topology Appl. 157 (2010), 53–61, characterize strongly
  zero-dimensional spaces among the spaces with a continuous selection for `F(X)` by the existence of many
  special selections. Their Theorem 1.5 asks for a selection of the required kind for every closed set and
  each of its neighbourhoods; from a base of clopen sets alone they obtain only the version for single
  points (Theorem 1.4). We do not see how this would give Theorem 1, and their Question 6 leaves the
  dimension problem for metrizable spaces open.

## References

* [C] M. M. Choban, *Many-valued mappings and Borel sets. I, II*, Trans. Moscow Math. Soc. 22, 23 (1970).
* [EHM] R. Engelking, R. W. Heath, E. Michael, *Topological well-ordering and continuous selections*,
  Invent. Math. 6 (1968), 150–158.
* [G26] V. Gutev, *On the variety of hyperspace selections*,
  [arXiv:2606.01431v3](https://arxiv.org/abs/2606.01431v3).
* [GN01] V. Gutev, T. Nogura, *Selections and order-like relations*, Appl. Gen. Topol. 2 (2001), 205–218.
* [GN04] V. Gutev, T. Nogura, *Some problems on selections for hyperspace topologies*, Appl. Gen. Topol. 5
  (2004), 71–78.
* [GN07] V. Gutev, T. Nogura, *Selection problems for hyperspaces*, in: E. Pearl (ed.), Open Problems in
  Topology II, Elsevier 2007, 161–170.
* [M] E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951), 152–182.
* [MPP] J. van Mill, J. Pelant, R. Pol, *Selections that characterize topological completeness*, Fund.
  Math. 149 (1996), 127–141.
* [RS] D. Repovš, P. V. Semenov, *Continuous selections of multivalued mappings*, in: M. Hušek, J. van
  Mill (eds.), Recent Progress in General Topology II, Elsevier 2002, 423–461.
