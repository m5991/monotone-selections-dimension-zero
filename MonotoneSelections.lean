/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# Continuous monotone selections and dimension zero

Main statements, all in the namespace `MonotoneDimension`:

* `main_theorem`: for a nonempty metrizable space `X` the following are equivalent: `X` has a base of
  clopen sets and is Sorgenfrey well-orderable; `X` has a base of clopen sets and a continuous monotone
  selection for its nonempty closed subsets; `X` is completely metrizable and strongly zero-dimensional;
  `X` is homeomorphic to a closed subspace of `D^ℕ` with `D` discrete.
* `stronglyZeroDimensional_of_monotoneSelection`: the answer to Question 15 of V. Gutev and T. Nogura,
  *Selection problems for hyperspaces* (Open Problems in Topology II, Chapter 17), for monotone
  selections.
* `sorgenfreyWellOrderable_iff_stronglyZeroDimensional`: for completely metrizable spaces with a base of
  clopen sets the conclusions of Problem 388 and of Question 15 are equivalent.
* `problem_388_iff_question_15`: for these spaces the two questions are equivalent.
* `stronglyZeroDimensional_iff_cover`: a check of the definition of "strongly zero-dimensional".

The written proof is in `PROOF.md`.
-/

universe u

open TopologicalSpace Set

/-! ## Definitions

The next four definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

def SorgenfreyWellOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X ∧ ∀ s ∈ closedFamily X, ∃ x, IsLeast s x

/-! The other definitions are ours. -/

/-- A continuous selection `f` is monotone if `f S = f T` for all `S ⊆ T` with `f T ∈ S`. -/
def IsMonotoneSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  IsSelection D f ∧ ∀ S ∈ D, ∀ T ∈ D, S ⊆ T → f T ∈ S → f S = f T

/-- Two disjoint closed sets can be separated by a clopen set. For a normal space this means that the
covering dimension is at most zero. -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

/-- A linear order whose rays are open and for which every nonempty closed set has a least element. -/
structure IsMonotoneOrder (X : Type*) [TopologicalSpace X] [LinearOrder X] : Prop where
  isOpen_Iio : ∀ a : X, IsOpen (Iio a)
  isOpen_Ioi : ∀ a : X, IsOpen (Ioi a)
  exists_isLeast : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m, IsLeast S m

namespace MonotoneDimension

open Topology Filter

/-! ## Monotone selections and monotone orders -/

section OrderToSelection

variable {X : Type*} [TopologicalSpace X] [LinearOrder X]

section
attribute [local instance] TopologicalSpace.vietoris

/-- The least elements form a monotone selection. -/
theorem isMonotoneSelection (hX : IsMonotoneOrder X) {f : Set X → X}
    (hf : ∀ S ∈ closedFamily X, IsLeast S (f S)) : IsMonotoneSelection (closedFamily X) f := by
  refine ⟨⟨?_, fun S hS => (hf S hS).1⟩, fun S hS T hT hST h => le_antisymm ((hf S hS).2 h)
    ((hf T hT).2 (hST (hf S hS).1))⟩
  intro S hS
  obtain ⟨hm, hmin⟩ := hf S hS
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU hmU
  -- open sets `A` and `B` such that every point of `A` is smaller than every point of `B`
  obtain ⟨A, B, hA, hB, hmA, hSB, hAB⟩ : ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ f S ∈ A ∧
      S \ U ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, a < b := by
    by_cases hne : (S \ U).Nonempty
    · obtain ⟨m', hm', hmin'⟩ := hX.exists_isLeast (S \ U) (hS.2.sdiff hU) hne
      have hmm : f S < m' := lt_of_le_of_ne (hmin hm'.1) fun h => hm'.2 (h ▸ hmU)
      by_cases hc : ∃ c, f S < c ∧ c < m'
      · obtain ⟨c, hc1, hc2⟩ := hc
        exact ⟨Iio c, Ioi c, hX.isOpen_Iio c, hX.isOpen_Ioi c, hc1,
          fun x hx => hc2.trans_le (hmin' hx), fun a ha b hb => lt_trans ha hb⟩
      · refine ⟨Iio m', Ioi (f S), hX.isOpen_Iio m', hX.isOpen_Ioi _, hmm,
          fun x hx => hmm.trans_le (hmin' hx), fun a ha b hb => ?_⟩
        exact lt_of_le_of_lt (not_lt.1 fun h => hc ⟨a, h, ha⟩) hb
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, mem_univ _,
        fun x hx => absurd ⟨x, hx⟩ hne, fun _ _ b hb => absurd hb (notMem_empty b)⟩
  have h1 : ∀ᶠ T in 𝓝[closedFamily X] S, T ⊆ U ∪ B :=
    mem_nhdsWithin_of_mem_nhds ((hU.union hB).powerset_vietoris.mem_nhds fun x hx => by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr (hSB ⟨hx, hxU⟩))
  have h2 : ∀ᶠ T in 𝓝[closedFamily X] S, (T ∩ (U ∩ A)).Nonempty :=
    mem_nhdsWithin_of_mem_nhds ((TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
      (hU.inter hA)).mem_nhds ⟨f S, hm, hmU, hmA⟩)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with T hT1 hT2 hT
  obtain ⟨a, haT, haU, haA⟩ := hT2
  obtain ⟨hmT, hminT⟩ := hf T hT
  change f T ∈ U
  rcases hT1 hmT with h | h
  · exact h
  · exact absurd (hAB a haA _ h) (not_lt.2 (hminT haT))

end

theorem exists_least [Nonempty X] (hX : IsMonotoneOrder X) :
    ∃ f : Set X → X, ∀ S ∈ closedFamily X, IsLeast S (f S) := by
  have h : ∀ S : Set X, ∃ m, S ∈ closedFamily X → IsLeast S m := by
    intro S
    by_cases hS : S ∈ closedFamily X
    · obtain ⟨m, hm⟩ := hX.exists_isLeast S hS.2 hS.1
      exact ⟨m, fun _ => hm⟩
    · exact ⟨Classical.arbitrary X, fun h => absurd h hS⟩
  choose f hf using h
  exact ⟨f, hf⟩

theorem exists_monotoneSelection [Nonempty X] (hX : IsMonotoneOrder X) :
    ∃ f, IsMonotoneSelection (closedFamily X) f := by
  obtain ⟨f, hf⟩ := exists_least hX
  exact ⟨f, isMonotoneSelection hX hf⟩

end OrderToSelection
/-! ## Sequences of locally constant maps -/

section Classes

variable {X α : Type*} {p : ℕ → X → α}

/-- The points `y` with the same first `n` values `p 0 y, …, p (n - 1) y` as `x`. -/
def cls (p : ℕ → X → α) (n : ℕ) (x : X) : Set X := {y | ∀ k < n, p k y = p k x}

theorem mem_cls_self (n : ℕ) (x : X) : x ∈ cls p n x := fun _ _ => rfl

variable [TopologicalSpace X]

theorem isClopen_cls (hp : ∀ n, IsLocallyConstant (p n)) (n : ℕ) (x : X) :
    IsClopen (cls p n x) := by
  have h : cls p n x = ⋂ k ∈ Finset.range n, {y | p k y = p k x} := by
    ext y
    simp [cls]
  rw [h]
  exact isClopen_biInter_finset fun k _ => (hp k).isClopen_fiber _

/-- The classes of the sequence `p` form neighbourhood bases. -/
def IsBaseSeq (p : ℕ → X → α) : Prop :=
  ∀ x, ∀ U ∈ 𝓝 x, ∃ n, cls p n x ⊆ U

/-- A sequence of points whose tails lie in one class of every level converges. -/
def CompleteSeq (p : ℕ → X → α) : Prop :=
  ∀ x : ℕ → X, (∀ n, ∀ m ≥ n, x m ∈ cls p n (x n)) → ∃ a, Tendsto x atTop (𝓝 a)

end Classes

/-! ### The lexicographic order -/

section LexOrder

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] {p : ℕ → X → α}

theorem isOpen_lex (hp : ∀ n, IsLocallyConstant (p n)) (a : X) :
    IsOpen {x | ∃ n, (∀ k < n, p k x = p k a) ∧ p n x < p n a} ∧
      IsOpen {x | ∃ n, (∀ k < n, p k a = p k x) ∧ p n a < p n x} := by
  constructor <;>
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨n, h1, h2⟩
    filter_upwards [(isClopen_cls hp (n + 1) x).isOpen.mem_nhds (mem_cls_self _ x)] with y hy
    refine ⟨n, fun k hk => ?_, ?_⟩
    · simpa only [hy k (by omega)] using h1 k hk
    · simpa only [hy n (by omega)] using h2

/-- The lexicographic infimum of a nonempty set: a sequence `c` of values such that points of `S` share
arbitrarily many values with `c`, and no point of `S` comes before `c`. -/
theorem exists_lexInf {X α : Type*} [LinearOrder α] [WellFoundedLT α] (p : ℕ → X → α) {S : Set X}
    (hne : S.Nonempty) : ∃ c : ℕ → α, (∀ n, ∃ x ∈ S, ∀ k < n, p k x = c k) ∧
      ∀ y ∈ S, (∀ k, p k y = c k) ∨ ∃ n, (∀ k < n, p k y = c k) ∧ c n < p n y := by
  classical
  -- minimise the values one after the other
  have hstep : ∀ (n : ℕ) (T : Set X), T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, p n x ≤ p n y := by
    intro n T hT
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (wellFounded_lt (α := α)).has_min (p n '' T) (hT.image _)
    exact ⟨x, hx, fun y hy => not_lt.1 (h _ (mem_image_of_mem _ hy))⟩
  have : Nonempty X := ⟨hne.some⟩
  choose! m hmT hm using hstep
  let T : ℕ → Set X := fun n => Nat.rec S (fun n T => T ∩ {x | p n x = p n (m n T)}) n
  have hT1 : ∀ n, T (n + 1) = T n ∩ {x | p n x = p n (m n (T n))} := fun n => rfl
  have hTne : ∀ n, (T n).Nonempty := by
    intro n
    induction n with
    | zero => exact hne
    | succ n ih => exact ⟨m n (T n), hmT n _ ih, rfl⟩
  have hTanti : Antitone T := antitone_nat_of_succ_le fun n => by
    rw [hT1]
    exact inter_subset_left
  have hval : ∀ n, ∀ y ∈ T n, ∀ k < n, p k y = p k (m k (T k)) := by
    intro n y hy k hk
    have h1 : y ∈ T (k + 1) := hTanti hk hy
    rw [hT1] at h1
    exact h1.2
  refine ⟨fun k => p k (m k (T k)), fun n => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := hTne n
    exact ⟨x, hTanti (Nat.zero_le n) hx, hval n x hx⟩
  · by_cases h : ∀ k, p k y = p k (m k (T k))
    · exact Or.inl h
    · right
      push Not at h
      have h1 : ∀ k < Nat.find h, p k y = p k (m k (T k)) :=
        fun k hk => not_not.1 (Nat.find_min h hk)
      have h2 : ∀ k ≤ Nat.find h, y ∈ T k := by
        intro k
        induction k with
        | zero => exact fun _ => hy
        | succ k ih =>
          intro hk
          rw [hT1]
          exact ⟨ih (by omega), h1 k (by omega)⟩
      exact ⟨Nat.find h, h1, lt_of_le_of_ne (hm _ _ (hTne _) y (h2 _ le_rfl))
        (Ne.symm (Nat.find_spec h))⟩

theorem exists_isLeast_lex [T1Space X] [WellFoundedLT α] (hp : ∀ n, IsLocallyConstant (p n))
    (hb : IsBaseSeq p) (hc : CompleteSeq p) {S : Set X} (hcl : IsClosed S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, y = m ∨ ∃ n, (∀ k < n, p k m = p k y) ∧ p n m < p n y := by
  obtain ⟨c, h1, h2⟩ := exists_lexInf p hne
  choose x hxS hx using h1
  obtain ⟨m, hm⟩ := hc x fun n j hj k hk => (hx j k (hk.trans_le hj)).trans (hx n k hk).symm
  have hmc : ∀ k, p k m = c k := by
    intro k
    obtain ⟨j, hj1, hj2⟩ := ((hm.eventually ((isClopen_cls hp (k + 1) m).isOpen.mem_nhds
      (mem_cls_self _ m))).and (eventually_gt_atTop k)).exists
    exact (hj1 k k.lt_succ_self).symm.trans (hx j k hj2)
  refine ⟨m, hcl.mem_of_tendsto hm (Eventually.of_forall hxS), fun y hy => ?_⟩
  rcases h2 y hy with h | ⟨n, h, h'⟩
  · left
    by_contra hcon
    obtain ⟨n, hn⟩ := hb m _ (isOpen_compl_singleton.mem_nhds (Ne.symm hcon))
    exact @hn y (fun k _ => (h k).trans (hmc k).symm) rfl
  · exact Or.inr ⟨n, fun k hk => (hmc k).trans (h k hk).symm, by rwa [hmc n]⟩

/-- If the classes of `p` form a base and `p` is complete, then `X` has a monotone order. -/
theorem exists_isMonotoneOrder [T1Space X] [WellFoundedLT α] (hp : ∀ n, IsLocallyConstant (p n))
    (hb : IsBaseSeq p) (hc : CompleteSeq p) :
    ∃ o : LinearOrder X, @IsMonotoneOrder X _ o := by
  have hinj : Function.Injective fun x => toLex fun n => p n x := by
    intro x y hxy
    by_contra hcon
    obtain ⟨n, hn⟩ := hb x _ (isOpen_compl_singleton.mem_nhds hcon)
    exact @hn y (fun k _ => (congrFun (toLex.injective hxy) k).symm) rfl
  let o : LinearOrder X := LinearOrder.lift' (fun x => toLex fun n => p n x) hinj
  have hlt : ∀ x y : X, x < y ↔ ∃ n, (∀ k < n, p k x = p k y) ∧ p n x < p n y := fun x y => Iff.rfl
  refine ⟨o, ⟨fun a => ?_, fun a => ?_, fun S hS hne => ?_⟩⟩
  · exact (isOpen_lex hp a).1
  · exact (isOpen_lex hp a).2
  · obtain ⟨m, hm, h⟩ := exists_isLeast_lex hp hb hc hS hne
    refine ⟨m, hm, fun y hy => ?_⟩
    rcases h y hy with rfl | h
    · exact le_rfl
    · exact le_of_lt ((hlt m y).2 h)

end LexOrder

/-! ### Strongly zero-dimensional metrizable spaces -/

section StronglyZero

/-- A step function. In a strongly zero-dimensional metric space the identity can be approximated by
locally constant maps. -/
theorem exists_step {X : Type*} [MetricSpace X] (h0 : StronglyZeroDimensional X) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : X → X, IsLocallyConstant p ∧ ∀ y, dist y (p y) < ε := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT X
  -- `c x` is the first point with distance less than `ε` from `x`
  have hc : ∀ x : X, ∃ c, dist x c < ε ∧ ∀ c', dist x c' < ε → c ≤ c' := by
    intro x
    obtain ⟨c, hc, h⟩ := (wellFounded_lt (α := X)).has_min {c | dist x c < ε}
      ⟨x, by simpa using hε⟩
    exact ⟨c, hc, fun c' hc' => not_lt.1 (h c' hc')⟩
  choose c hc1 hc2 using hc
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let G : ℕ → Set X := fun n => {x | dist x (c x) + δ n ≤ ε}
  -- points of `G n` with different first points are far from each other
  have hfar : ∀ n, ∀ x ∈ G n, ∀ y ∈ G n, dist x y < δ n → c x = c y := by
    have key : ∀ n, ∀ x ∈ G n, ∀ y, dist x y < δ n → c y ≤ c x := by
      intro n x hx y hxy
      refine hc2 y _ ?_
      have h1 : dist x (c x) + δ n ≤ ε := hx
      have h2 := dist_triangle y x (c x)
      rw [dist_comm y x] at h2
      linarith
    exact fun n x hx y hy hxy =>
      le_antisymm (key n y hy x (dist_comm x y ▸ hxy)) (key n x hx y hxy)
  let O : ℕ → Set X := fun n => ⋃ x ∈ G n, Metric.ball x (δ n / 2)
  have hO : ∀ n, IsOpen (O n) := fun n => isOpen_biUnion fun x _ => Metric.isOpen_ball
  have hGO : ∀ n, closure (G n) ⊆ O n := by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (δ n / 2) (by have := hδ n; positivity)
    exact mem_biUnion hx hxy
  choose C hC1 hC2 hC3 using fun n => h0 (closure (G n)) (O n)ᶜ isClosed_closure
    (hO n).isClosed_compl (disjoint_compl_right_iff_subset.2 (hGO n))
  have hCO : ∀ n, C n ⊆ O n := fun n => disjoint_compl_right_iff_subset.1 (hC3 n)
  have hex : ∀ y, ∃ n, y ∈ C n := by
    intro y
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 (hc1 y)) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, hC2 n (subset_closure ?_)⟩
    change dist y (c y) + (1 / 2 : ℝ) ^ n ≤ ε
    linarith
  have hw : ∀ y, ∃ x ∈ G (Nat.find (hex y)), dist y x < δ (Nat.find (hex y)) / 2 := by
    intro y
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hCO _ (Nat.find_spec (hex y)))
    exact ⟨x, hx, hxy⟩
  choose w hwG hwd using hw
  refine ⟨fun y => c (w y), (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun y => ?_⟩
  · have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ C (Nat.find (hex y)) :=
      (hC1 _).isOpen.mem_nhds (Nat.find_spec (hex y))
    have h2 : ∀ᶠ y' in 𝓝 y, ∀ k ∈ Finset.range (Nat.find (hex y)), y' ∉ C k := by
      rw [Filter.eventually_all_finset]
      exact fun k hk => (hC1 k).compl.isOpen.mem_nhds (Nat.find_min (hex y) (Finset.mem_range.1 hk))
    have h3 : ∀ᶠ y' in 𝓝 y, dist y' (w y) < δ (Nat.find (hex y)) / 2 :=
      Metric.isOpen_ball.mem_nhds (hwd y)
    filter_upwards [h1, h2, h3] with y' h1 h2 h3
    have h4 : Nat.find (hex y') = Nat.find (hex y) :=
      (Nat.find_eq_iff _).2 ⟨h1, fun k hk => h2 k (Finset.mem_range.2 hk)⟩
    have h5 := hwG y'
    have h6 := hwd y'
    rw [h4] at h5 h6
    refine hfar _ _ h5 _ (hwG y) ?_
    have h7 := dist_triangle (w y') y' (w y)
    rw [dist_comm (w y') y'] at h7
    linarith
  · have h1 : dist (w y) (c (w y)) + δ (Nat.find (hex y)) ≤ ε := hwG y
    have h2 := hwd y
    have h3 := dist_triangle y (w y) (c (w y))
    have h4 := hδ (Nat.find (hex y))
    linarith

/-- Locally constant maps `p n` with values close to the identity. -/
theorem exists_steps {X : Type*} [MetricSpace X] (h0 : StronglyZeroDimensional X) :
    ∃ p : ℕ → X → X, (∀ n, IsLocallyConstant (p n)) ∧ IsBaseSeq p ∧
      (CompleteSpace X → CompleteSeq p) := by
  choose p hp hd using fun n : ℕ => exists_step h0 (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hcls : ∀ n x y, y ∈ cls p (n + 1) x → dist y x < 2 * (1 / 2) ^ n := by
    intro n x y hy
    have h1 := hd n y
    rw [hy n (Nat.lt_succ_self n)] at h1
    have h2 := hd n x
    have h3 := dist_triangle_right y x (p n x)
    linarith
  have hsmall : ∀ ε > 0, ∃ n : ℕ, 2 * (1 / 2 : ℝ) ^ n < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by linarith⟩
  refine ⟨p, hp, fun x U hU => ?_, fun _ x hx => ?_⟩
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 1, fun y hy => h ((hcls n x y hy).trans hn)⟩
  · refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 1, fun m hm => (hcls n _ _ (hx (n + 1) m hm)).trans hn⟩

end StronglyZero

/-! ### A monotone selection consists of the least elements for a monotone order -/

section SelectionToOrder
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

theorem continuous_pair : Continuous fun p : X × X => ({p.1, p.2} : Set X) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  have key : ∀ U : Set X, (fun p : X × X => ({p.1, p.2} : Set X)) ⁻¹' U.powerset = U ×ˢ U := by
    intro U
    ext p
    simp only [mem_preimage, mem_powerset_iff, insert_subset_iff, singleton_subset_iff, mem_prod]
  exact ⟨fun U hU => key U ▸ hU.prod hU, fun U hU => key U ▸ hU.prod hU⟩

/-- Put `x ≤ y` if `f {x, y} = x`. -/
theorem exists_order [T2Space X] {f : Set X → X} (hf : IsMonotoneSelection (closedFamily X) f) :
    ∃ o : LinearOrder X, @IsMonotoneOrder X _ o := by
  classical
  obtain ⟨⟨hfc, hfm⟩, hmono⟩ := hf
  have hpD : ∀ x y : X, ({x, y} : Set X) ∈ closedFamily X :=
    fun x y => ⟨⟨x, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩
  have hpair : ∀ S ∈ closedFamily X, ∀ y ∈ S, f {f S, y} = f S := fun S hS y hy =>
    hmono _ (hpD _ _) S hS (insert_subset (hfm S hS) (singleton_subset_iff.2 hy)) (mem_insert _ _)
  let o : LinearOrder X :=
    { le := fun x y => f {x, y} = x
      le_refl := fun x => by
        have := hfm _ (hpD x x)
        simpa using this
      le_trans := by
        intro x y z hxy hyz
        have hT : ({x, y, z} : Set X) ∈ closedFamily X :=
          ⟨⟨x, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩
        have h1 : ∀ m w : X, m = f {x, y, z} → w ∈ ({x, y, z} : Set X) → f {m, w} = m := by
          rintro m w rfl hw
          exact hpair _ hT w hw
        rcases hfm _ hT with h | h | h
        · exact h1 x z h.symm (by simp)
        · have h2 := h1 y x h.symm (by simp)
          rw [pair_comm] at h2
          have h3 : x = y := hxy.symm.trans h2
          rw [h3]
          exact hyz
        · have h2 := h1 z y (mem_singleton_iff.1 h).symm (by simp)
          rw [pair_comm] at h2
          have h3 : y = z := hyz.symm.trans h2
          rw [← h3]
          exact hxy
      le_antisymm := fun x y hxy hyx => by
        rw [pair_comm] at hyx
        exact hxy.symm.trans hyx
      le_total := fun x y => by
        rcases hfm _ (hpD x y) with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rw [pair_comm]
          exact h
      toDecidableLE := Classical.decRel _ }
  have hc : Continuous fun p : X × X => f {p.1, p.2} :=
    hfc.comp_continuous continuous_pair fun p => hpD p.1 p.2
  refine ⟨o, ⟨fun a => ?_, fun a => ?_, fun S hS hne => ?_⟩⟩
  · have h : @Iio X o.toPreorder a = {y : X | f {a, y} = a}ᶜ := by
      ext y
      exact (@not_le X o a y).symm
    rw [h]
    exact (isClosed_eq (hc.comp (Continuous.prodMk continuous_const continuous_id))
      continuous_const).isOpen_compl
  · have h : @Ioi X o.toPreorder a = {y : X | f {y, a} = y}ᶜ := by
      ext y
      exact (@not_le X o y a).symm
    rw [h]
    exact (isClosed_eq (hc.comp (Continuous.prodMk continuous_id continuous_const))
      continuous_id).isOpen_compl
  · exact ⟨f S, hfm S ⟨hne, hS⟩, fun y hy => hpair S ⟨hne, hS⟩ y hy⟩

end SelectionToOrder

/-! ## A monotone order gives dimension zero -/

section Dimension

/-- `c` chooses for every point of `G`, in a locally constant way, a member of `U` that contains it. -/
def Good {X : Type*} [TopologicalSpace X] (U : Set (Set X)) (G : Set X) : Prop :=
  ∃ c : X → Set X, ∀ x ∈ G, c x ∈ U ∧ x ∈ c x ∧ ∀ᶠ y in 𝓝 x, c y = c x

/-! ### Step 1: good sets -/

theorem good_mono {X : Type*} [TopologicalSpace X] {U : Set (Set X)} {G K : Set X}
    (h : G ⊆ K) (hK : Good U K) : Good U G := by
  obtain ⟨c, hc⟩ := hK
  exact ⟨c, fun x hx => hc x (h hx)⟩

theorem good_const {X : Type*} [TopologicalSpace X] {U : Set (Set X)} {G V : Set X}
    (hV : V ∈ U) (h : G ⊆ V) : Good U G := by
  refine ⟨fun _ => V, ?_⟩
  intro x hx
  refine ⟨hV, h hx, ?_⟩
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- Glue along a set `A` that is relatively clopen in `G`. -/
theorem good_split {X : Type*} [TopologicalSpace X] {U : Set (Set X)} {G A : Set X}
    (h1 : ∀ x ∈ G, x ∈ A → A ∈ 𝓝 x) (h2 : ∀ x ∈ G, x ∉ A → Aᶜ ∈ 𝓝 x)
    (hA : Good U (G ∩ A)) (hB : Good U (G \ A)) : Good U G := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨fun x => if x ∈ A then a x else b x, ?_⟩
  intro x hx
  by_cases hxA : x ∈ A
  · obtain ⟨p1, p2, p3⟩ := ha x ⟨hx, hxA⟩
    have e : (if x ∈ A then a x else b x) = a x := ite_eq_left hxA
    refine ⟨?_, ?_, ?_⟩
    · show (if x ∈ A then a x else b x) ∈ U
      rw [e]
      exact p1
    · show x ∈ (if x ∈ A then a x else b x)
      rw [e]
      exact p2
    · filter_upwards [p3, h1 x hx hxA] with y hy hyA
      show (if y ∈ A then a y else b y) = (if x ∈ A then a x else b x)
      rw [e, ite_eq_left hyA]
      exact hy
  · obtain ⟨p1, p2, p3⟩ := hb x ⟨hx, hxA⟩
    have e : (if x ∈ A then a x else b x) = b x := ite_eq_right hxA
    refine ⟨?_, ?_, ?_⟩
    · show (if x ∈ A then a x else b x) ∈ U
      rw [e]
      exact p1
    · show x ∈ (if x ∈ A then a x else b x)
      rw [e]
      exact p2
    · filter_upwards [p3, h2 x hx hxA] with y hy hyA
      have hyA' : y ∉ A := hyA
      show (if y ∈ A then a y else b y) = (if x ∈ A then a x else b x)
      rw [e, ite_eq_right hyA']
      exact hy

theorem good_union_clopen {X : Type*} [TopologicalSpace X] {U : Set (Set X)} {G C V : Set X}
    (hG : Good U G) (hC : IsClopen C) (hV : V ∈ U) (hCV : C ⊆ V) : Good U (G ∪ C) := by
  refine good_split (A := C) ?_ ?_ ?_ ?_
  · intro x _ hx
    exact hC.isOpen.mem_nhds hx
  · intro x _ hx
    exact hC.isClosed.isOpen_compl.mem_nhds hx
  · exact good_const hV (fun x hx => hCV hx.2)
  · refine good_mono ?_ hG
    intro x hx
    rcases hx.1 with h | h
    · exact h
    · exact absurd h hx.2

/-! ### Step 2, part A: the step function `H` -/

/-- The ball of radius `(1/2)^n` around `e` is strictly bounded by a point of `I`. -/
def SmallBall {X : Type*} [MetricSpace X] [LinearOrder X] (I : Set X) (e : X) (n : ℕ) : Prop :=
  ∃ y ∈ I, ∀ z : X, dist z e < (1 / 2 : ℝ) ^ n → z < y

theorem half_pow_anti (m k : ℕ) : (1 / 2 : ℝ) ^ (m + k) ≤ (1 / 2 : ℝ) ^ m := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have h1 : (1 / 2 : ℝ) ^ (m + (k + 1)) = (1 / 2 : ℝ) ^ (m + k) * (1 / 2) :=
      pow_succ (1 / 2 : ℝ) (m + k)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + k) := by positivity
    linarith

theorem exists_smallBall {X : Type*} [MetricSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (I : Set X)
    (hIm : ∀ x ∈ I, ∃ y ∈ I, x < y) (e : X) (he : e ∈ I) :
    ∃ n : ℕ, SmallBall I e n := by
  obtain ⟨y, hy, hey⟩ := hIm e he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hl y) e hey
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, y, hy, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.ball e ε := Metric.mem_ball.mpr (lt_trans hz hn)
  exact hball hz'

theorem exists_least_smallBall {X : Type*} [MetricSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (I : Set X)
    (hIm : ∀ x ∈ I, ∃ y ∈ I, x < y) (e : X) (he : e ∈ I) :
    ∃ n0 : ℕ, SmallBall I e n0 ∧ ∀ n : ℕ, SmallBall I e n → n0 ≤ n := by
  classical
  have h : ∃ n : ℕ, SmallBall I e n := exists_smallBall hl I hIm e he
  exact ⟨Nat.find h, Nat.find_spec h, fun n hn => Nat.find_min' h hn⟩

theorem exists_step_at {X : Type*} [MetricSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (I : Set X)
    (hIm : ∀ x ∈ I, ∃ y ∈ I, x < y) (e : X) :
    ∃ h : X, e ∈ I → (h ∈ I ∧ ∀ n : ℕ, SmallBall I e n →
      ∀ z : X, dist z e < (1 / 2 : ℝ) ^ n → z < h) := by
  by_cases he : e ∈ I
  · obtain ⟨n0, h0, hleast⟩ := exists_least_smallBall hl I hIm e he
    obtain ⟨y, hy, hz⟩ := h0
    refine ⟨y, fun _ => ⟨hy, ?_⟩⟩
    intro n hn z hzn
    have hle : n0 ≤ n := hleast n hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = n0 + k := ⟨n - n0, by omega⟩
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n0 := by
      rw [hk]
      exact half_pow_anti n0 k
    exact hz z (lt_of_lt_of_le hzn h1)
  · exact ⟨e, fun h => absurd h he⟩

theorem exists_stepFunction {X : Type*} [MetricSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (I : Set X)
    (hIm : ∀ x ∈ I, ∃ y ∈ I, x < y) :
    ∃ H : X → X, (∀ e ∈ I, H e ∈ I ∧ e < H e) ∧
      ∀ x ∈ I, ∃ r : ℝ, 0 < r ∧
        ∀ e ∈ I, ∀ d : X, dist e x < r → dist d x < r → d < H e := by
  choose H hH using exists_step_at hl I hIm
  refine ⟨H, ?_, ?_⟩
  · intro e he
    refine ⟨(hH e he).1, ?_⟩
    obtain ⟨n, hn⟩ := exists_smallBall hl I hIm e he
    refine (hH e he).2 n hn e ?_
    rw [dist_self]
    positivity
  · intro x hx
    obtain ⟨m, hm⟩ := exists_smallBall hl I hIm x hx
    obtain ⟨y, hy, hmy⟩ := hm
    have e1 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) := pow_succ (1 / 2 : ℝ) m
    have e2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2) :=
      pow_succ (1 / 2 : ℝ) (m + 1)
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    refine ⟨(1 / 2 : ℝ) ^ (m + 2), by positivity, ?_⟩
    intro e he d hex hdx
    have hP : SmallBall I e (m + 1) := by
      refine ⟨y, hy, ?_⟩
      intro z hz
      apply hmy z
      have h3 : dist z x ≤ dist z e + dist e x := dist_triangle z e x
      linarith
    refine (hH e he).2 (m + 1) hP d ?_
    have h4 : dist d e ≤ dist d x + dist e x := dist_triangle_right d e x
    linarith

/-! ### Step 2, part B: the tower generated by `H` and suprema -/

/-- The smallest set closed under `H` and under suprema that lie in `I`. -/
inductive Tower {X : Type*} [LinearOrder X] (I : Set X) (H : X → X) : X → Prop
  | succ (x : X) (hx : Tower I H x) : Tower I H (H x)
  | sup (S : Set X) (s : X) (hS : ∀ x ∈ S, Tower I H x) (hs : s ∈ I)
      (hub : ∀ x ∈ S, x ≤ s) (hlub : ∀ y : X, (∀ x ∈ S, x ≤ y) → s ≤ y) : Tower I H s

theorem tower_sub {X : Type*} [LinearOrder X] {I : Set X} {H : X → X}
    (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e) {d : X} (hd : Tower I H d) : d ∈ I := by
  induction hd with
  | succ x hx ih => exact (hH x ih).1
  | sup S s hS hs hub hlub ih => exact hs

theorem tower_cmp {X : Type*} [LinearOrder X] {I : Set X} {H : X → X}
    (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e) (d : X)
    (hd : ∀ e : X, Tower I H e → e < d → H e ≤ d) (e : X) (he : Tower I H e) :
    e ≤ d ∨ H d ≤ e := by
  induction he with
  | succ x hx ih =>
    rcases ih with h | h
    · rcases lt_or_eq_of_le h with h' | h'
      · exact Or.inl (hd x hx h')
      · exact Or.inr (le_of_eq (by rw [h']))
    · exact Or.inr (le_trans h (le_of_lt (hH x (tower_sub hH hx)).2))
  | sup S s hS hs hub hlub ih =>
    by_cases hex : ∃ x ∈ S, d < x
    · obtain ⟨x, hxS, hxd⟩ := hex
      rcases ih x hxS with h | h
      · exact absurd h (not_le.mpr hxd)
      · exact Or.inr (le_trans h (hub x hxS))
    · have hall : ∀ x ∈ S, x ≤ d :=
        fun x hx => not_lt.mp (fun h => hex ⟨x, hx, h⟩)
      exact Or.inl (hlub d hall)

theorem tower_step {X : Type*} [LinearOrder X] {I : Set X} {H : X → X}
    (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e) (d : X) (hd : Tower I H d) :
    ∀ e : X, Tower I H e → e < d → H e ≤ d := by
  induction hd with
  | succ x hx ih =>
    intro e he hlt
    rcases tower_cmp hH x ih e he with h | h
    · rcases lt_or_eq_of_le h with h' | h'
      · exact le_trans (ih e he h') (le_of_lt (hH x (tower_sub hH hx)).2)
      · exact le_of_eq (by rw [h'])
    · exact absurd hlt (not_lt.mpr h)
  | sup S s hS hs hub hlub ih =>
    intro e he hlt
    by_cases hex : ∃ x ∈ S, e < x
    · obtain ⟨x, hxS, hxe⟩ := hex
      exact le_trans (ih x hxS e he hxe) (hub x hxS)
    · have hall : ∀ x ∈ S, x ≤ e :=
        fun x hx => not_lt.mp (fun h => hex ⟨x, hx, h⟩)
      exact absurd hlt (not_lt.mpr (hlub e hall))

theorem isClosed_ub {X : Type*} [TopologicalSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (S : Set X) :
    IsClosed {y : X | ∀ a ∈ S, a ≤ y} := by
  have h1 : {y : X | ∀ a ∈ S, a ≤ y} = ⋂ a ∈ S, {y : X | y < a}ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_lt]
  rw [h1]
  exact isClosed_biInter (fun a _ => (hl a).isClosed_compl)

/-- Every point of `I` lies in an interval `[l, H l)` with `l` in the tower. -/
theorem tower_floor {X : Type*} [TopologicalSpace X] [LinearOrder X]
    (hl : ∀ a : X, IsOpen {x : X | x < a})
    (hmin : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x)
    {I : Set X} (hIl : ∀ x ∈ I, ∀ y : X, y ≤ x → y ∈ I)
    {H : X → X} (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e) (x : X) (hx : x ∈ I) :
    ∃ l : X, Tower I H l ∧ l ≤ x ∧ x < H l := by
  have hcl : IsClosed {y : X | ∀ a ∈ {z : X | Tower I H z ∧ z ≤ x}, a ≤ y} :=
    isClosed_ub hl {z : X | Tower I H z ∧ z ≤ x}
  have hxub : ∀ a ∈ {z : X | Tower I H z ∧ z ≤ x}, a ≤ x := fun a ha => ha.2
  have hne : ({y : X | ∀ a ∈ {z : X | Tower I H z ∧ z ≤ x}, a ≤ y}).Nonempty := ⟨x, hxub⟩
  obtain ⟨l, hlub, hlmin⟩ := hmin _ hcl hne
  have hlub' : ∀ a ∈ {z : X | Tower I H z ∧ z ≤ x}, a ≤ l := hlub
  have hlx : l ≤ x := hlmin x hxub
  have hlI : l ∈ I := hIl x hx l hlx
  have hT : Tower I H l :=
    Tower.sup {z : X | Tower I H z ∧ z ≤ x} l (fun a ha => ha.1) hlI hlub'
      (fun y hy => hlmin y hy)
  refine ⟨l, hT, hlx, ?_⟩
  by_contra hcon
  have h1 : H l ≤ x := not_lt.mp hcon
  have h2 : H l ≤ l := hlub' (H l) ⟨Tower.succ l hT, h1⟩
  exact absurd (hH l hlI).2 (not_lt.mpr h2)

theorem tower_floor_unique {X : Type*} [LinearOrder X] {I : Set X} {H : X → X}
    (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e) (y l k : X)
    (h1 : Tower I H l) (h2 : Tower I H k)
    (h3 : l ≤ y) (h4 : y < H l) (h5 : k ≤ y) (h6 : y < H k) : l = k := by
  rcases lt_trichotomy l k with h | h | h
  · exact absurd (le_trans (tower_step hH k h2 l h1 h) h5) (not_le.mpr h4)
  · exact h
  · exact absurd (le_trans (tower_step hH l h1 k h2 h) h3) (not_le.mpr h6)

/-- Every point of `I` has a ball that contains at most one point of the tower. -/
theorem tower_discrete {X : Type*} [MetricSpace X] [LinearOrder X] {I : Set X} {H : X → X}
    (hH : ∀ e ∈ I, H e ∈ I ∧ e < H e)
    (hHr : ∀ x ∈ I, ∃ r : ℝ, 0 < r ∧
      ∀ e ∈ I, ∀ d : X, dist e x < r → dist d x < r → d < H e)
    (x : X) :
    ∃ r : ℝ, x ∈ I → (0 < r ∧ ∀ d e : X, Tower I H d → Tower I H e →
      dist d x < r → dist e x < r → d = e) := by
  by_cases hx : x ∈ I
  · obtain ⟨r, hr0, hrr⟩ := hHr x hx
    refine ⟨r, fun _ => ⟨hr0, ?_⟩⟩
    intro d e hd he hdx hex
    rcases lt_trichotomy d e with h | h | h
    · exact absurd (tower_step hH e he d hd h)
        (not_le.mpr (hrr d (tower_sub hH hd) e hdx hex))
    · exact h
    · exact absurd (tower_step hH d hd e he h)
        (not_le.mpr (hrr e (tower_sub hH he) d hex hdx))
  · exact ⟨1, fun h => absurd h hx⟩

/-! ### Step 2, part C: a discrete family of small clopen sets -/

theorem exists_small_clopen {X : Type*} [MetricSpace X]
    (hz : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ V)
    (U : Set (Set X)) (hU : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ)
    (d : X) (r : ℝ) (hr : 0 < r) :
    ∃ V v : Set X, IsClopen V ∧ d ∈ V ∧ (∀ z ∈ V, dist z d < r) ∧ V ⊆ v ∧ v ∈ U := by
  have hd : d ∈ ⋃₀ U := by
    rw [hc]
    exact Set.mem_univ d
  obtain ⟨v, hvU, hdv⟩ := Set.mem_sUnion.mp hd
  have h1 : Metric.ball d r ∩ v ∈ 𝓝 d :=
    Filter.inter_mem (Metric.ball_mem_nhds d hr) ((hU v hvU).mem_nhds hdv)
  obtain ⟨C, hC, hdC, hCs⟩ := hz d _ h1
  refine ⟨C, v, hC, hdC, ?_, ?_, hvU⟩
  · intro z hzC
    exact Metric.mem_ball.mp (hCs hzC).1
  · intro z hzC
    exact (hCs hzC).2

theorem family_sep {X : Type*} [MetricSpace X] {T : X → Prop} {ρ : X → ℝ}
    (hρ0 : ∀ d : X, T d → 0 < ρ d)
    (hρ : ∀ x : X, T x → ∀ d e : X, T d → T e → dist d x < ρ x → dist e x < ρ x → d = e)
    (d e : X) (hd : T d) (he : T e) (hne : d ≠ e) : ρ d ≤ dist d e := by
  by_contra hcon
  have h1 : dist d e < ρ d := not_le.mp hcon
  have h2 : dist e d < ρ d := by
    rw [dist_comm e d]
    exact h1
  have h3 : dist d d < ρ d := by
    rw [dist_self]
    exact hρ0 d hd
  exact hne (hρ d hd d e hd he h3 h2)

theorem family_disjoint {X : Type*} [MetricSpace X] {T : X → Prop} {ρ : X → ℝ}
    {V : X → Set X}
    (hρ0 : ∀ d : X, T d → 0 < ρ d)
    (hρ : ∀ x : X, T x → ∀ d e : X, T d → T e → dist d x < ρ x → dist e x < ρ x → d = e)
    (hV : ∀ d : X, T d → ∀ z ∈ V d, dist z d < ρ d / 4)
    (d e z : X) (hd : T d) (he : T e) (hzd : z ∈ V d) (hze : z ∈ V e) : d = e := by
  by_contra hne
  have h1 : ρ d ≤ dist d e := family_sep hρ0 hρ d e hd he hne
  have h2 : ρ e ≤ dist e d := family_sep hρ0 hρ e d he hd (fun h => hne h.symm)
  have h3 : dist e d = dist d e := dist_comm e d
  have h4 : dist z d < ρ d / 4 := hV d hd z hzd
  have h5 : dist z e < ρ e / 4 := hV e he z hze
  have h6 : dist d e ≤ dist z d + dist z e := dist_triangle_left d e z
  have h7 : 0 ≤ dist d e := dist_nonneg
  linarith

theorem family_local {X : Type*} [MetricSpace X] {T : X → Prop} {ρ : X → ℝ}
    {V : X → Set X}
    (hρ0 : ∀ d : X, T d → 0 < ρ d)
    (hρ : ∀ x : X, T x → ∀ d e : X, T d → T e → dist d x < ρ x → dist e x < ρ x → d = e)
    (hV : ∀ d : X, T d → ∀ z ∈ V d, dist z d < ρ d / 4)
    (x : X) (r : ℝ)
    (hx : ∀ d e : X, T d → T e → dist d x < r → dist e x < r → d = e)
    (d e z w : X) (hd : T d) (he : T e) (hzd : z ∈ V d) (hwe : w ∈ V e)
    (hzx : dist z x < r / 2) (hwx : dist w x < r / 2) : d = e := by
  by_contra hne
  have h1 : ρ d ≤ dist d e := family_sep hρ0 hρ d e hd he hne
  have h2 : ρ e ≤ dist e d := family_sep hρ0 hρ e d he hd (fun h => hne h.symm)
  have h3 : dist e d = dist d e := dist_comm e d
  have h4 : dist z d < ρ d / 4 := hV d hd z hzd
  have h5 : dist w e < ρ e / 4 := hV e he w hwe
  have h6 : dist d x ≤ dist z d + dist z x := dist_triangle_left d x z
  have h7 : dist e x ≤ dist w e + dist w x := dist_triangle_left e x w
  have h8 : dist d e ≤ dist d x + dist e x := dist_triangle_right d e x
  have h9 : dist d x < r := by linarith
  have h10 : dist e x < r := by linarith
  exact hne (hx d e hd he h9 h10)

theorem family_compl_nhds {X : Type*} [MetricSpace X] {T : X → Prop} {V : X → Set X}
    (hVcl : ∀ d : X, T d → IsClosed (V d)) (x : X) (r : ℝ) (hr : 0 < r)
    (hx : ∀ d e z w : X, T d → T e → z ∈ V d → w ∈ V e →
      dist z x < r → dist w x < r → d = e)
    (hxW : x ∉ {y : X | ∃ d : X, T d ∧ y ∈ V d}) :
    {y : X | ∃ d : X, T d ∧ y ∈ V d}ᶜ ∈ 𝓝 x := by
  have hb : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  by_cases h : ∃ d z : X, T d ∧ z ∈ V d ∧ dist z x < r
  · obtain ⟨d, z, hd, hzd, hzx⟩ := h
    have hxd : x ∉ V d := fun h' => hxW ⟨d, hd, h'⟩
    have hn : (V d)ᶜ ∈ 𝓝 x := (hVcl d hd).isOpen_compl.mem_nhds hxd
    filter_upwards [hb, hn] with y hy hyd
    have hyd' : y ∉ V d := hyd
    show ¬ (∃ d : X, T d ∧ y ∈ V d)
    rintro ⟨e, he, hye⟩
    have hde : d = e := hx d e z y hd he hzd hye hzx (Metric.mem_ball.mp hy)
    apply hyd'
    rw [hde]
    exact hye
  · filter_upwards [hb] with y hy
    show ¬ (∃ d : X, T d ∧ y ∈ V d)
    rintro ⟨e, he, hye⟩
    exact h ⟨e, y, he, hye, Metric.mem_ball.mp hy⟩

theorem good_family {X : Type*} [TopologicalSpace X] {U : Set (Set X)} {T : X → Prop}
    {V v : X → Set X}
    (hVo : ∀ d : X, T d → IsOpen (V d)) (hVv : ∀ d : X, T d → V d ⊆ v d)
    (hvU : ∀ d : X, T d → v d ∈ U)
    (hdis : ∀ d e z : X, T d → T e → z ∈ V d → z ∈ V e → d = e) :
    Good U {y : X | ∃ d : X, T d ∧ y ∈ V d} := by
  have hk0 : ∀ y : X, ∃ d : X, (∃ d' : X, T d' ∧ y ∈ V d') → (T d ∧ y ∈ V d) := by
    intro y
    by_cases h : ∃ d' : X, T d' ∧ y ∈ V d'
    · obtain ⟨d, hd⟩ := h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨y, fun h' => absurd h' h⟩
  choose k hk using hk0
  refine ⟨fun y => v (k y), ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hk x hx
  refine ⟨hvU (k x) h1, hVv (k x) h1 h2, ?_⟩
  filter_upwards [(hVo (k x) h1).mem_nhds h2] with y hy
  obtain ⟨h3, h4⟩ := hk y ⟨k x, h1, hy⟩
  have h5 : k y = k x := hdis (k y) (k x) y h3 h1 h4 hy
  show v (k y) = v (k x)
  rw [h5]

/-! ### Step 2, part D: the open intervals between points of the tower -/

theorem good_cells {X : Type*} [TopologicalSpace X] [LinearOrder X] {U : Set (Set X)}
    {I : Set X} {T : X → Prop} {H : X → X} {G : Set X}
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (hr : ∀ a : X, IsOpen {x : X | a < x})
    (hTH : ∀ d : X, T d → H d ∈ I)
    (hIl : ∀ x ∈ I, ∀ y : X, y ≤ x → y ∈ I)
    (hfl : ∀ x ∈ I, ∃ l : X, T l ∧ l ≤ x ∧ x < H l)
    (huniq : ∀ y l k : X, T l → T k → l ≤ y → y < H l → k ≤ y → y < H k → l = k)
    (hgood : ∀ x ∈ I, Good U {y : X | y ≤ x})
    (hGI : ∀ x ∈ G, x ∈ I) (hGT : ∀ x ∈ G, ¬ T x) : Good U G := by
  have hk0 : ∀ x : X, ∃ l : X, x ∈ I → (T l ∧ l ≤ x ∧ x < H l) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨l, hl'⟩ := hfl x hx
      exact ⟨l, fun _ => hl'⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose k hk using hk0
  have hc0 : ∀ d : X, ∃ c : X → Set X, T d → ∀ x : X, x ≤ H d →
      (c x ∈ U ∧ x ∈ c x ∧ ∀ᶠ y in 𝓝 x, c y = c x) := by
    intro d
    by_cases hd : T d
    · obtain ⟨c, hc⟩ := hgood (H d) (hTH d hd)
      exact ⟨c, fun _ x hx => hc x hx⟩
    · exact ⟨fun _ => Set.univ, fun h => absurd h hd⟩
  choose c hc using hc0
  refine ⟨fun x => c (k x) x, ?_⟩
  intro x hx
  have hxI : x ∈ I := hGI x hx
  obtain ⟨h1, h2, h3⟩ := hk x hxI
  obtain ⟨q1, q2, q3⟩ := hc (k x) h1 x (le_of_lt h3)
  have hne : k x ≠ x := by
    intro h
    have h1' : T (k x) := h1
    rw [h] at h1'
    exact hGT x hx h1'
  have hlt : k x < x := lt_of_le_of_ne h2 hne
  refine ⟨q1, q2, ?_⟩
  have n1 : {y : X | k x < y} ∈ 𝓝 x := (hr (k x)).mem_nhds hlt
  have n2 : {y : X | y < H (k x)} ∈ 𝓝 x := (hl (H (k x))).mem_nhds h3
  filter_upwards [q3, n1, n2] with y hy hy1 hy2
  have hy1' : k x < y := hy1
  have hy2' : y < H (k x) := hy2
  have hyI : y ∈ I := hIl (H (k x)) (hTH (k x) h1) y (le_of_lt hy2')
  obtain ⟨h4, h5, h6⟩ := hk y hyI
  have h7 : k y = k x := huniq y (k y) (k x) h4 h1 h5 h6 (le_of_lt hy1') hy2'
  show c (k y) y = c (k x) x
  rw [h7]
  exact hy

/-! ### Step 2: the main lemma -/

theorem good_of_noMax {X : Type*} [MetricSpace X] [LinearOrder X]
    (hz : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ V)
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (hr : ∀ a : X, IsOpen {x : X | a < x})
    (hmin : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x)
    (U : Set (Set X)) (hU : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ)
    (I : Set X) (hIl : ∀ x ∈ I, ∀ y : X, y ≤ x → y ∈ I)
    (hIm : ∀ x ∈ I, ∃ y ∈ I, x < y)
    (hgood : ∀ x ∈ I, Good U {y : X | y ≤ x}) : Good U I := by
  obtain ⟨H, hH, hHr⟩ := exists_stepFunction hl I hIm
  choose ρ hρ using tower_discrete hH hHr
  have hTI : ∀ d : X, Tower I H d → d ∈ I := fun d hd => tower_sub hH hd
  have hρ0 : ∀ d : X, Tower I H d → 0 < ρ d := fun d hd => (hρ d (hTI d hd)).1
  have hρ1 : ∀ x : X, Tower I H x → ∀ d e : X, Tower I H d → Tower I H e →
      dist d x < ρ x → dist e x < ρ x → d = e := fun x hx => (hρ x (hTI x hx)).2
  have hV0 : ∀ d : X, ∃ V v : Set X, Tower I H d →
      (IsClopen V ∧ d ∈ V ∧ (∀ z ∈ V, dist z d < ρ d / 4) ∧ V ⊆ v ∧ v ∈ U) := by
    intro d
    by_cases hd : Tower I H d
    · have hpos : 0 < ρ d / 4 := by
        have h := hρ0 d hd
        linarith
      obtain ⟨V, v, h⟩ := exists_small_clopen hz U hU hc d (ρ d / 4) hpos
      exact ⟨V, v, fun _ => h⟩
    · exact ⟨Set.univ, Set.univ, fun h => absurd h hd⟩
  choose V v hV using hV0
  have hVb : ∀ d : X, Tower I H d → ∀ z ∈ V d, dist z d < ρ d / 4 :=
    fun d hd => (hV d hd).2.2.1
  have hdis : ∀ d e z : X, Tower I H d → Tower I H e → z ∈ V d → z ∈ V e → d = e :=
    fun d e z hd he h1 h2 =>
      family_disjoint (T := Tower I H) (ρ := ρ) (V := V) hρ0 hρ1 hVb d e z hd he h1 h2
  have hW : Good U {y : X | ∃ d : X, Tower I H d ∧ y ∈ V d} :=
    good_family (T := Tower I H) (V := V) (v := v)
      (fun d hd => (hV d hd).1.isOpen) (fun d hd => (hV d hd).2.2.2.1)
      (fun d hd => (hV d hd).2.2.2.2) hdis
  refine good_split (A := {y : X | ∃ d : X, Tower I H d ∧ y ∈ V d}) ?_ ?_ ?_ ?_
  · intro x _ hxW
    obtain ⟨d, hd, hxd⟩ := hxW
    have h1 : V d ∈ 𝓝 x := (hV d hd).1.isOpen.mem_nhds hxd
    filter_upwards [h1] with y hy
    exact ⟨d, hd, hy⟩
  · intro x hx hxW
    have h0 := hρ x hx
    have hpos : 0 < ρ x / 2 := by
      have h := h0.1
      linarith
    refine family_compl_nhds (T := Tower I H) (V := V)
      (fun d hd => (hV d hd).1.isClosed) x (ρ x / 2) hpos ?_ hxW
    intro d e z w hd he hzd hwe hzx hwx
    exact family_local (T := Tower I H) (ρ := ρ) (V := V) hρ0 hρ1 hVb x (ρ x) h0.2
      d e z w hd he hzd hwe hzx hwx
  · exact good_mono (K := {y : X | ∃ d : X, Tower I H d ∧ y ∈ V d}) (fun x hx => hx.2) hW
  · refine good_cells (I := I) (T := Tower I H) (H := H) hl hr ?_ hIl ?_ ?_ hgood ?_ ?_
    · intro d hd
      exact (hH d (hTI d hd)).1
    · intro x hx
      exact tower_floor hl hmin hIl hH x hx
    · intro y l k h1 h2 h3 h4 h5 h6
      exact tower_floor_unique hH y l k h1 h2 h3 h4 h5 h6
    · intro x hx
      exact hx.1
    · intro x hx hT
      exact hx.2 ⟨x, hT, (hV x hT).2.1⟩

theorem good_of_initial {X : Type*} [MetricSpace X] [LinearOrder X]
    (hz : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ V)
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (hr : ∀ a : X, IsOpen {x : X | a < x})
    (hmin : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x)
    (U : Set (Set X)) (hU : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ)
    (I : Set X) (hIl : ∀ x ∈ I, ∀ y : X, y ≤ x → y ∈ I)
    (hgood : ∀ x ∈ I, Good U {y : X | y ≤ x}) : Good U I := by
  by_cases hIm : ∀ x ∈ I, ∃ y ∈ I, x < y
  · exact good_of_noMax hz hl hr hmin U hU hc I hIl hIm hgood
  · have h : ∃ x ∈ I, ∀ y ∈ I, y ≤ x := by
      by_contra hcon
      apply hIm
      intro x hx
      by_contra hcon2
      exact hcon ⟨x, hx, fun y hy => not_lt.mp (fun hxy => hcon2 ⟨y, hy, hxy⟩)⟩
    obtain ⟨x, hx, hmax⟩ := h
    exact good_mono (K := {y : X | y ≤ x}) (fun y hy => hmax y hy) (hgood x hx)

/-! ### Step 3: conclusion -/

theorem good_univ_metric {X : Type*} [MetricSpace X] [LinearOrder X]
    (hz : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ V)
    (hl : ∀ a : X, IsOpen {x : X | x < a}) (hr : ∀ a : X, IsOpen {x : X | a < x})
    (hmin : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x)
    (U : Set (Set X)) (hU : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ) : Good U univ := by
  have hall : ∀ x : X, Good U {y : X | y ≤ x} := by
    by_contra hcon
    have hne : ({x : X | ¬ Good U {y : X | y ≤ x}}).Nonempty := by
      by_contra hemp
      apply hcon
      intro x
      by_contra hx
      exact hemp ⟨x, hx⟩
    obtain ⟨b, hb⟩ := hne
    obtain ⟨m, hm, hmle⟩ := hmin (closure {x : X | ¬ Good U {y : X | y ≤ x}})
      isClosed_closure ⟨b, subset_closure hb⟩
    have hI : Good U {y : X | y < m} := by
      refine good_of_initial hz hl hr hmin U hU hc {y : X | y < m} ?_ ?_
      · intro x hx y hyx
        have hx' : x < m := hx
        show y < m
        exact lt_of_le_of_lt hyx hx'
      · intro x hx
        have hx' : x < m := hx
        by_contra hbad
        have hxB : x ∈ {x : X | ¬ Good U {y : X | y ≤ x}} := hbad
        have h1 : m ≤ x := hmle x (subset_closure hxB)
        exact absurd hx' (not_lt.mpr h1)
    obtain ⟨V, v, hVc, hmV, _, hVv, hvU⟩ :=
      exists_small_clopen hz U hU hc m (1 : ℝ) one_pos
    have hIV : Good U ({y : X | y < m} ∪ V) := good_union_clopen hI hVc hvU hVv
    have hex : ∃ x : X, ¬ Good U {y : X | y ≤ x} ∧ ∀ y : X, y ≤ x → (y < m ∨ y ∈ V) := by
      by_cases hS : ({y : X | y < m}ᶜ ∩ Vᶜ).Nonempty
      · have hScl : IsClosed ({y : X | y < m}ᶜ ∩ Vᶜ) :=
          IsClosed.inter (hl m).isClosed_compl hVc.isOpen.isClosed_compl
        obtain ⟨y0, hy0, hy0min⟩ := hmin _ hScl hS
        have h0 : ¬ y0 < m := hy0.1
        have h0' : y0 ∉ V := hy0.2
        have h1 : m ≤ y0 := not_lt.mp h0
        have h2 : m ≠ y0 := by
          intro h
          have hmV' : m ∈ V := hmV
          rw [h] at hmV'
          exact h0' hmV'
        have h3 : m < y0 := lt_of_le_of_ne h1 h2
        obtain ⟨x, hx1, hx2⟩ := _root_.mem_closure_iff.mp hm {z : X | z < y0} (hl y0) h3
        have hx1' : x < y0 := hx1
        refine ⟨x, hx2, ?_⟩
        intro y hyx
        by_contra hcon2
        have h4 : ¬ y < m := fun h => hcon2 (Or.inl h)
        have h5 : y ∉ V := fun h => hcon2 (Or.inr h)
        have h6 : y0 ≤ y := hy0min y ⟨h4, h5⟩
        exact absurd (lt_of_le_of_lt (le_trans h6 hyx) hx1') (lt_irrefl y0)
      · refine ⟨b, hb, ?_⟩
        intro y _
        by_contra hcon2
        have h4 : ¬ y < m := fun h => hcon2 (Or.inl h)
        have h5 : y ∉ V := fun h => hcon2 (Or.inr h)
        exact hS ⟨y, h4, h5⟩
    obtain ⟨x, hx1, hx2⟩ := hex
    exact hx1 (good_mono (K := {y : X | y < m} ∪ V) (fun y hy => hx2 y hy) hIV)
  exact good_of_initial hz hl hr hmin U hU hc Set.univ
    (fun _ _ y _ => Set.mem_univ y) (fun x _ => hall x)

/-- In a metrizable space with a base of clopen sets and a monotone order, every open cover has a
locally constant choice. -/
theorem good_univ {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [LinearOrder X] (hX : IsMonotoneOrder X) (U : Set (Set X)) (hU : ∀ V ∈ U, IsOpen V)
    (hc : ⋃₀ U = univ) : Good U univ := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  refine good_univ_metric (fun x V hV => ?_) hX.isOpen_Iio hX.isOpen_Ioi (fun S hS hne => ?_) U hU hc
  · obtain ⟨C, ⟨hC, hxC⟩, hCV⟩ := (nhds_basis_isClopen x).mem_iff.1 hV
    exact ⟨C, hC, hxC, hCV⟩
  · obtain ⟨m, hm⟩ := hX.exists_isLeast S hS hne
    exact ⟨m, hm.1, fun x hx => hm.2 hx⟩

end Dimension

/-! ## Completeness, and closed subspaces of `D^ℕ` -/

section Completeness

/-- A locally constant choice for a cover can be taken locally constant everywhere. -/
theorem exists_isLocallyConstant {X : Type*} [TopologicalSpace X] {U : Set (Set X)}
    (h : Good U univ) : ∃ c : X → Set X, IsLocallyConstant c ∧ ∀ x, c x ∈ U ∧ x ∈ c x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (IsLocallyConstant.iff_eventually_eq _).2 fun x => (hc x (mem_univ x)).2.2,
    fun x => ⟨(hc x (mem_univ x)).1, (hc x (mem_univ x)).2.1⟩⟩

/-- One step of the construction. Every fibre of `p` is cut into small pieces, each of which has an
upper bound in the fibre. -/
theorem exists_refinement {X : Type*} [MetricSpace X] [ZeroDimensionalSpace X] [LinearOrder X]
    (hX : IsMonotoneOrder X) {p : X → Set X} (hp : IsLocallyConstant p) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : X → Set X, IsLocallyConstant q ∧ (∀ x y, q x = q y → p x = p y) ∧
      (∀ x y, q x = q y → dist x y < 2 * ε) ∧
      ∀ x, ∃ b, p b = p x ∧ ∀ y, q y = q x → y ≤ b := by
  let U : Set (Set X) := {V | IsOpen V ∧ ∃ x b, p b = p x ∧ ∀ y ∈ V, p y = p x ∧ dist y x < ε ∧ y ≤ b}
  have hc : ⋃₀ U = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h1 : IsOpen ({y | p y = p x} ∩ Metric.ball x ε) :=
      (hp.isOpen_fiber _).inter Metric.isOpen_ball
    by_cases h : ∃ b, p b = p x ∧ x < b
    · obtain ⟨b, hb, hxb⟩ := h
      exact mem_sUnion.2 ⟨({y | p y = p x} ∩ Metric.ball x ε) ∩ Iio b, ⟨h1.inter (hX.isOpen_Iio b),
        x, b, hb, fun y hy => ⟨hy.1.1, hy.1.2, le_of_lt hy.2⟩⟩, ⟨rfl, Metric.mem_ball_self hε⟩, hxb⟩
    · exact mem_sUnion.2 ⟨{y | p y = p x} ∩ Metric.ball x ε, ⟨h1, x, x, rfl,
        fun y hy => ⟨hy.1, hy.2, not_lt.1 fun hxy => h ⟨y, hy.1, hxy⟩⟩⟩, rfl, Metric.mem_ball_self hε⟩
  obtain ⟨q, hq, hqU⟩ := exists_isLocallyConstant (good_univ hX U (fun V hV => hV.1) hc)
  refine ⟨q, hq, fun x y hxy => ?_, fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨⟨-, z, b, -, h⟩, hx⟩ := hqU x
    exact (h x hx).1.trans (h y (hxy ▸ (hqU y).2)).1.symm
  · obtain ⟨⟨-, z, b, -, h⟩, hx⟩ := hqU x
    have h1 := (h x hx).2.1
    have h2 := (h y (hxy ▸ (hqU y).2)).2.1
    have h3 := dist_triangle_right x y z
    linarith
  · obtain ⟨⟨-, z, b, hb, h⟩, hx⟩ := hqU x
    exact ⟨b, hb.trans (h x hx).1.symm, fun y hyx => (h y (hyx ▸ (hqU y).2)).2.2⟩

/-- A monotone order gives a complete sequence of locally constant maps whose classes form
neighbourhood bases. -/
theorem exists_completeSeq {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] [LinearOrder X] (hX : IsMonotoneOrder X) :
    ∃ p : ℕ → X → Set X, (∀ n, IsLocallyConstant (p n)) ∧ IsBaseSeq p ∧ CompleteSeq p := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  have hstep : ∀ (n : ℕ) (p : {p : X → Set X // IsLocallyConstant p}),
      ∃ q : {q : X → Set X // IsLocallyConstant q}, (∀ x y, q.1 x = q.1 y → p.1 x = p.1 y) ∧
        (∀ x y, q.1 x = q.1 y → dist x y < 2 * (1 / 2 : ℝ) ^ n) ∧
        ∀ x, ∃ b, p.1 b = p.1 x ∧ ∀ y, q.1 y = q.1 x → y ≤ b := by
    intro n p
    obtain ⟨q, hq, h⟩ := exists_refinement hX p.2 (show (0 : ℝ) < (1 / 2) ^ n by positivity)
    exact ⟨⟨q, hq⟩, h⟩
  choose r hr1 hr2 hr3 using hstep
  let P : ℕ → {p : X → Set X // IsLocallyConstant p} :=
    fun n => Nat.rec ⟨fun _ => ∅, IsLocallyConstant.const ∅⟩ (fun n p => r n p) n
  have hP1 : ∀ n x y, (P (n + 1)).1 x = (P (n + 1)).1 y → (P n).1 x = (P n).1 y :=
    fun n => hr1 n (P n)
  have hP2 : ∀ n x y, (P (n + 1)).1 x = (P (n + 1)).1 y → dist x y < 2 * (1 / 2 : ℝ) ^ n :=
    fun n => hr2 n (P n)
  have hP3 : ∀ n x, ∃ b, (P n).1 b = (P n).1 x ∧ ∀ y, (P (n + 1)).1 y = (P (n + 1)).1 x → y ≤ b :=
    fun n => hr3 n (P n)
  have hanti : ∀ x y m n, n ≤ m → (P m).1 x = (P m).1 y → (P n).1 x = (P n).1 y := by
    intro x y m n hnm
    induction m, hnm using Nat.le_induction with
    | base => exact id
    | succ m _ ih => exact fun h => ih (hP1 m x y h)
  have hsmall : ∀ ε > 0, ∃ n : ℕ, 2 * (1 / 2 : ℝ) ^ n < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by linarith⟩
  refine ⟨fun n => (P n).1, fun n => (P n).2, fun x U hU => ?_, fun x hx => ?_⟩
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 2, fun y hy => h ((hP2 n y x (hy (n + 1) (by omega))).trans hn)⟩
  · -- `x m` and `x n` lie in the same fibre of `P k` if `k < n ≤ m`
    have hx' : ∀ k m, k + 1 ≤ m → (P k).1 (x m) = (P k).1 (x (k + 1)) :=
      fun k m hm => hx (k + 1) m hm k (Nat.lt_succ_self k)
    -- `b k` is an upper bound of the fibre of level `k + 1` in the fibre of level `k`
    choose b hb1 hb2 using fun k => hP3 k (x (k + 2))
    have hbx : ∀ k m, k + 1 ≤ m → (P k).1 (b k) = (P k).1 (x m) := fun k m hm =>
      (hb1 k).trans ((hx' k (k + 2) (by omega)).trans (hx' k m hm).symm)
    have hbb : ∀ k m, k ≤ m → (P k).1 (b m) = (P k).1 (b k) := fun k m hkm =>
      (hanti _ _ m k hkm (hbx m (m + 1) le_rfl)).trans (hbx k (m + 1) (by omega)).symm
    have hanti' : Antitone b := antitone_nat_of_succ_le fun k => hb2 k _
      ((hbx (k + 1) (k + 2) (by omega)))
    -- the least element of the closure of the set of all `b k`
    obtain ⟨a, ha, hamin⟩ := hX.exists_isLeast (closure (range b)) isClosed_closure
      ⟨b 0, subset_closure (mem_range_self 0)⟩
    have hab : ∀ k, (P k).1 a = (P k).1 (b k) := by
      intro k
      by_contra hcon
      -- then `a` is one of the points `b j` with `j < k`
      have h1 : a ∈ closure (b '' {j | j < k}) := by
        rw [mem_closure_iff_nhds]
        intro V hV
        have h2 : {y | (P k).1 y = (P k).1 a} ∈ 𝓝 a :=
          ((P k).2.isOpen_fiber _).mem_nhds rfl
        obtain ⟨_, ⟨hyV, hy⟩, j, rfl⟩ := mem_closure_iff_nhds.1 ha _ (Filter.inter_mem hV h2)
        refine ⟨b j, hyV, j, ?_, rfl⟩
        by_contra hj
        exact hcon (hy.symm.trans (hbb k j (not_lt.1 hj)))
      rw [((finite_lt_nat k).image b).isClosed.closure_eq] at h1
      obtain ⟨j, hj, rfl⟩ := h1
      have h3 : b k = b j := le_antisymm (hanti' (le_of_lt hj))
        (hamin (subset_closure (mem_range_self k)))
      exact hcon (by rw [h3])
    refine ⟨a, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 2, fun m hm => (hP2 n _ _ ((hbx (n + 1) m hm).symm.trans (hab (n + 1)).symm)).trans hn⟩

/-- A complete sequence of locally constant maps whose classes form neighbourhood bases gives a closed
embedding into `D^ℕ` for a discrete space `D`. -/
theorem isClosedEmbedding_seq {X α : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace α]
    [DiscreteTopology α] {p : ℕ → X → α} (hp : ∀ n, IsLocallyConstant (p n)) (hb : IsBaseSeq p)
    (hc : CompleteSeq p) : IsClosedEmbedding fun x n => p n x := by
  have hcont : Continuous fun x n => p n x := continuous_pi fun n => (hp n).continuous
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont (fun x y hxy => ?_)
    fun S hS => ?_
  · by_contra hcon
    obtain ⟨n, hn⟩ := hb x _ (isOpen_compl_singleton.mem_nhds hcon)
    exact @hn y (fun k _ => (congrFun hxy k).symm) rfl
  · refine isClosed_of_closure_subset fun u hu => ?_
    have h1 : ∀ n, ∃ x ∈ S, ∀ k < n, p k x = u k := by
      intro n
      have h2 : {v : ℕ → α | ∀ k < n, v k = u k} ∈ 𝓝 u := by
        have h3 : {v : ℕ → α | ∀ k < n, v k = u k} = ⋂ k ∈ Finset.range n, {v | v k = u k} := by
          ext v
          simp
        rw [h3]
        refine (Filter.biInter_finset_mem _).2 fun k _ => ?_
        have h4 : IsOpen ((fun v : ℕ → α => v k) ⁻¹' {u k}) :=
          (isOpen_discrete {u k}).preimage (continuous_apply k)
        filter_upwards [h4.mem_nhds (mem_singleton (u k))] with v hv
        exact hv
      obtain ⟨_, hv, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hu _ h2
      exact ⟨x, hx, hv⟩
    choose x hxS hx using h1
    obtain ⟨a, ha⟩ := hc x fun n m hm k hk => (hx m k (hk.trans_le hm)).trans (hx n k hk).symm
    refine ⟨a, hS.mem_of_tendsto ha (Eventually.of_forall hxS), funext fun k => ?_⟩
    have h3 : ∀ᶠ m in atTop, p k (x m) = p k a :=
      ha.eventually ((hp k).isOpen_fiber (p k a) |>.mem_nhds rfl)
    obtain ⟨m, hm1, hm2⟩ := (h3.and (eventually_gt_atTop k)).exists
    exact hm1.symm.trans (hx m k hm2)

/-- A space with a sequence of locally constant maps whose classes form neighbourhood bases is
strongly zero-dimensional. -/
theorem stronglyZeroDimensional_of_isBaseSeq {X α : Type*} [TopologicalSpace X] {p : ℕ → X → α}
    (hp : ∀ n, IsLocallyConstant (p n)) (hb : IsBaseSeq p) : StronglyZeroDimensional X := by
  classical
  intro A B hA hB hAB
  have hex : ∀ x, ∃ n, Disjoint (cls p n x) A ∨ Disjoint (cls p n x) B := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨n, hn⟩ := hb x Bᶜ (hB.isOpen_compl.mem_nhds (disjoint_left.1 hAB hx))
      exact ⟨n, Or.inr (disjoint_left.2 fun y hy => hn hy)⟩
    · obtain ⟨n, hn⟩ := hb x Aᶜ (hA.isOpen_compl.mem_nhds hx)
      exact ⟨n, Or.inl (disjoint_left.2 fun y hy => hn hy)⟩
  have hcls : ∀ n x y, y ∈ cls p n x → ∀ k ≤ n, cls p k y = cls p k x := by
    intro n x y hy k hk
    ext z
    exact ⟨fun hz j hj => (hz j hj).trans (hy j (by omega)),
      fun hz j hj => (hz j hj).trans (hy j (by omega)).symm⟩
  -- `N x` is the least level at which the class of `x` misses `A` or `B`
  let N : X → ℕ := fun x => Nat.find (hex x)
  have hN : ∀ x, ∀ y ∈ cls p (N x) x, N y = N x := by
    intro x y hy
    refine (Nat.find_eq_iff _).2 ⟨?_, fun k hk => ?_⟩
    · rw [hcls _ x y hy _ le_rfl]
      exact Nat.find_spec (hex x)
    · rw [hcls _ x y hy k (le_of_lt hk)]
      exact Nat.find_min (hex x) hk
  let C : Set X := {x | ¬ Disjoint (cls p (N x) x) A}
  have hC : ∀ x, ∀ y ∈ cls p (N x) x, (y ∈ C ↔ x ∈ C) := by
    intro x y hy
    change ¬ Disjoint (cls p (N y) y) A ↔ ¬ Disjoint (cls p (N x) x) A
    rw [hN x y hy, hcls _ x y hy _ le_rfl]
  refine ⟨C, ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩,
    fun x hx => ?_, disjoint_left.2 fun x hx hxB => ?_⟩
  · filter_upwards [(isClopen_cls hp (N x) x).isOpen.mem_nhds (mem_cls_self _ x)] with y hy
    exact fun h => hx ((hC x y hy).1 h)
  · filter_upwards [(isClopen_cls hp (N x) x).isOpen.mem_nhds (mem_cls_self _ x)] with y hy
    exact (hC x y hy).2 hx
  · exact fun h => disjoint_left.1 h (mem_cls_self _ x) hx
  · exact disjoint_left.1 ((Nat.find_spec (hex x)).resolve_left hx) (mem_cls_self _ x) hxB

end Completeness

/-! ## The main theorem -/

section Main

/-- The order of a Sorgenfrey well-orderable space is a monotone order, and conversely. -/
theorem sorgenfreyWellOrderable_iff {X : Type*} [TopologicalSpace X] :
    SorgenfreyWellOrderable X ↔ ∃ o : LinearOrder X, @IsMonotoneOrder X _ o := by
  constructor
  · rintro ⟨o, h1, h2⟩
    exact ⟨o, ⟨fun a => h1 _ (GenerateOpen.basic _ ⟨a, Or.inr rfl⟩),
      fun a => h1 _ (GenerateOpen.basic _ ⟨a, Or.inl rfl⟩), fun S hS hne => h2 S ⟨hne, hS⟩⟩⟩
  · rintro ⟨o, h⟩
    refine ⟨o, le_generateFrom ?_, fun s hs => h.exists_isLeast s hs.2 hs.1⟩
    rintro _ ⟨a, rfl | rfl⟩
    · exact h.isOpen_Ioi a
    · exact h.isOpen_Iio a

/-- The coordinates of an embedding into `D^ℕ`. -/
theorem isBaseSeq_of_isClosedEmbedding {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] {F : X → ℕ → D} (hF : IsClosedEmbedding F) :
    (∀ n, IsLocallyConstant fun x => F x n) ∧ IsBaseSeq fun n x => F x n := by
  refine ⟨fun n => (IsLocallyConstant.iff_continuous _).2
    ((continuous_apply n).comp hF.continuous), fun x U hU => ?_⟩
  rw [hF.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨_, ⟨y, n, rfl⟩, hxy, h⟩ :=
    (PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ => D)).mem_nhds_iff.1 hV
  exact ⟨n, fun z hz => hVU (h fun k hk => (hz k hk).trans (hxy k hk))⟩

theorem zeroDimensionalSpace_of_strongly {X : Type*} [TopologicalSpace X] [T1Space X]
    (h0 : StronglyZeroDimensional X) : ZeroDimensionalSpace X := by
  refine zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.2 fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
  · obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨C, hC, hxC, hCV⟩ := h0 {x} Vᶜ isClosed_singleton hV.isClosed_compl
      (disjoint_singleton_left.2 fun h => h hxV)
    exact ⟨C, ⟨hC, hxC rfl⟩, (disjoint_compl_right_iff_subset.1 hCV).trans hVU⟩
  · rintro ⟨C, ⟨hC, hxC⟩, hCU⟩
    exact mem_of_superset (hC.isOpen.mem_nhds hxC) hCU

/-- **Main theorem.** For a nonempty metrizable space `X` the following are equivalent.

1. `X` has a base of clopen sets and is Sorgenfrey well-orderable.
2. `X` has a base of clopen sets, and there is a continuous monotone selection for the nonempty closed
   subsets of `X`.
3. `X` is completely metrizable, and disjoint closed subsets of `X` can be separated by clopen sets.
4. `X` is homeomorphic to a closed subspace of `D^ℕ` for some discrete space `D`. -/
theorem main_theorem (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [Nonempty X] :
    List.TFAE [
      ZeroDimensionalSpace X ∧ SorgenfreyWellOrderable X,
      ZeroDimensionalSpace X ∧ ∃ f, IsMonotoneSelection (closedFamily X) f,
      IsCompletelyMetrizableSpace X ∧ StronglyZeroDimensional X,
      ∃ (D : Type u) (_ : TopologicalSpace D) (_ : DiscreteTopology D) (F : X → ℕ → D),
        IsClosedEmbedding F] := by
  tfae_have 1 → 2 := by
    rintro ⟨h0, h⟩
    obtain ⟨o, ho⟩ := sorgenfreyWellOrderable_iff.1 h
    exact ⟨h0, @exists_monotoneSelection X _ o _ ho⟩
  tfae_have 2 → 4 := by
    rintro ⟨h0, f, hf⟩
    obtain ⟨o, ho⟩ := exists_order hf
    obtain ⟨p, hp, hb, hc⟩ := exists_completeSeq ho
    let t : TopologicalSpace (Set X) := ⊥
    have ht : DiscreteTopology (Set X) := ⟨rfl⟩
    exact ⟨Set X, t, ht, fun x n => p n x, isClosedEmbedding_seq hp hb hc⟩
  tfae_have 4 → 3 := by
    rintro ⟨D, _, _, F, hF⟩
    obtain ⟨hp, hb⟩ := isBaseSeq_of_isClosedEmbedding hF
    exact ⟨hF.IsCompletelyMetrizableSpace, stronglyZeroDimensional_of_isBaseSeq hp hb⟩
  tfae_have 3 → 1 := by
    rintro ⟨hX, h0⟩
    refine ⟨zeroDimensionalSpace_of_strongly h0, sorgenfreyWellOrderable_iff.2 ?_⟩
    let _ := upgradeIsCompletelyMetrizable X
    obtain ⟨p, hp, hb, hc⟩ := exists_steps h0
    obtain ⟨_, _⟩ := exists_wellFoundedLT X
    exact exists_isMonotoneOrder hp hb (hc inferInstance)
  tfae_finish

/-- The answer to the question of Gutev and Nogura for monotone selections: if the nonempty closed
subsets of a metrizable space with a base of clopen sets have a continuous monotone selection, then the
space is strongly zero-dimensional. -/
theorem stronglyZeroDimensional_of_monotoneSelection {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [ZeroDimensionalSpace X] {f : Set X → X}
    (hf : IsMonotoneSelection (closedFamily X) f) : StronglyZeroDimensional X := by
  have : Nonempty X := ⟨f ∅⟩
  have h : ZeroDimensionalSpace X ∧ ∃ f, IsMonotoneSelection (closedFamily X) f :=
    ⟨inferInstance, f, hf⟩
  have h2 : IsCompletelyMetrizableSpace X ∧ StronglyZeroDimensional X :=
    ((main_theorem X).out 2 3).1 h
  exact h2.2

/-- For completely metrizable spaces with a base of clopen sets the conclusion of Problem 388 (the space
is Sorgenfrey well-orderable) and the conclusion asked for in Question 15 (the space is strongly
zero-dimensional) are equivalent. -/
theorem sorgenfreyWellOrderable_iff_stronglyZeroDimensional {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [ZeroDimensionalSpace X] [Nonempty X] :
    SorgenfreyWellOrderable X ↔ StronglyZeroDimensional X := by
  have h := (main_theorem X).out 1 3
  have h' : (ZeroDimensionalSpace X ∧ SorgenfreyWellOrderable X) ↔
      (IsCompletelyMetrizableSpace X ∧ StronglyZeroDimensional X) := h
  exact ⟨fun h1 => (h'.1 ⟨inferInstance, h1⟩).2, fun h1 => (h'.2 ⟨inferInstance, h1⟩).2⟩

/-- For completely metrizable spaces with a base of clopen sets, Problem 388 (a positive answer) and
Question 15 (a negative answer: there is no such space with a selection and with positive dimension) are
equivalent. By a theorem of van Mill, Pelant and Pol, which is not proved here, "completely" can be
omitted on both sides. -/
theorem problem_388_iff_question_15 :
    (∀ (X : Type u) (_ : TopologicalSpace X), IsCompletelyMetrizableSpace X → ZeroDimensionalSpace X →
      HasSelection (closedFamily X) → SorgenfreyWellOrderable X) ↔
    ¬ ∃ (X : Type u) (_ : TopologicalSpace X), IsCompletelyMetrizableSpace X ∧ ZeroDimensionalSpace X ∧
      ¬ StronglyZeroDimensional X ∧ HasSelection (closedFamily X) := by
  constructor
  · rintro h ⟨X, _, h1, h2, h3, f, hf⟩
    have : Nonempty X := ⟨f ∅⟩
    exact h3 (sorgenfreyWellOrderable_iff_stronglyZeroDimensional.1 (h X _ h1 h2 ⟨f, hf⟩))
  · rintro h X _ h1 h2 ⟨f, hf⟩
    have : Nonempty X := ⟨f ∅⟩
    exact sorgenfreyWellOrderable_iff_stronglyZeroDimensional.2
      (by_contra fun h3 => h ⟨X, _, h1, h2, h3, f, hf⟩)

/-- A check of the definition of `StronglyZeroDimensional`: in metrizable spaces it says that every open
cover has a refinement that is a partition into clopen sets. -/
theorem stronglyZeroDimensional_iff_cover {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    StronglyZeroDimensional X ↔ ∀ U : Set (Set X), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
      ∃ P : Set (Set X), (∀ Q ∈ P, IsClopen Q ∧ ∃ V ∈ U, Q ⊆ V) ∧ ⋃₀ P = univ ∧
        P.PairwiseDisjoint id := by
  classical
  constructor
  · intro h0 U hU hc
    let _ : MetricSpace X := metrizableSpaceMetric X
    obtain ⟨p, hp, hb, -⟩ := exists_steps h0
    have hex : ∀ x, ∃ n, ∃ V ∈ U, cls p n x ⊆ V := by
      intro x
      obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hc ▸ mem_univ x)
      obtain ⟨n, hn⟩ := hb x V ((hU V hV).mem_nhds hxV)
      exact ⟨n, V, hV, hn⟩
    have hcls : ∀ n x y, y ∈ cls p n x → ∀ k ≤ n, cls p k y = cls p k x := by
      intro n x y hy k hk
      ext z
      exact ⟨fun hz j hj => (hz j hj).trans (hy j (by omega)),
        fun hz j hj => (hz j hj).trans (hy j (by omega)).symm⟩
    let N : X → ℕ := fun x => Nat.find (hex x)
    have hN : ∀ x, ∀ y ∈ cls p (N x) x, cls p (N y) y = cls p (N x) x := by
      intro x y hy
      have h1 : N y = N x := by
        refine (Nat.find_eq_iff _).2 ⟨?_, fun k hk => ?_⟩
        · rw [hcls _ x y hy _ le_rfl]
          exact Nat.find_spec (hex x)
        · rw [hcls _ x y hy k (le_of_lt hk)]
          exact Nat.find_min (hex x) hk
      rw [h1]
      exact hcls _ x y hy _ le_rfl
    refine ⟨range fun x => cls p (N x) x, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isClopen_cls hp _ x, Nat.find_spec (hex x)⟩
    · exact eq_univ_of_forall fun x => mem_sUnion.2 ⟨_, ⟨x, rfl⟩, mem_cls_self _ x⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      refine disjoint_left.2 fun z hzx hzy => hxy ?_
      exact (hN x z hzx).symm.trans (hN y z hzy)
  · intro h A B hA hB hAB
    obtain ⟨P, hP, hcov, hdis⟩ := h {Aᶜ, Bᶜ} (by
      rintro V (rfl | rfl)
      · exact hA.isOpen_compl
      · exact hB.isOpen_compl) (by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ A
      · exact mem_sUnion.2 ⟨Bᶜ, by simp, disjoint_left.1 hAB hx⟩
      · exact mem_sUnion.2 ⟨Aᶜ, by simp, hx⟩)
    refine ⟨⋃₀ {Q | Q ∈ P ∧ ¬ Disjoint Q A}, ⟨?_, isOpen_sUnion fun Q hQ => (hP Q hQ.1).1.isOpen⟩,
      fun x hx => ?_, disjoint_left.2 ?_⟩
    · have h1 : (⋃₀ {Q | Q ∈ P ∧ ¬ Disjoint Q A})ᶜ = ⋃₀ {Q | Q ∈ P ∧ Disjoint Q A} := by
        ext x
        obtain ⟨Q, hQ, hxQ⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
        constructor
        · intro hx
          refine mem_sUnion.2 ⟨Q, ⟨hQ, ?_⟩, hxQ⟩
          by_contra hcon
          exact hx (mem_sUnion.2 ⟨Q, ⟨hQ, hcon⟩, hxQ⟩)
        · rintro ⟨Q', ⟨hQ', hdis'⟩, hxQ'⟩ ⟨Q'', ⟨hQ'', hdis''⟩, hxQ''⟩
          have h2 : Q' = Q'' := by
            by_contra hne
            exact disjoint_left.1 (hdis hQ' hQ'' hne) hxQ' hxQ''
          exact hdis'' (h2 ▸ hdis')
      rw [← isOpen_compl_iff, h1]
      exact isOpen_sUnion fun Q hQ => (hP Q hQ.1).1.isOpen
    · obtain ⟨Q, hQ, hxQ⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
      exact mem_sUnion.2 ⟨Q, ⟨hQ, fun hd => disjoint_left.1 hd hxQ hx⟩, hxQ⟩
    · rintro x ⟨Q, ⟨hQ, hd⟩, hxQ⟩ hxB
      obtain ⟨V, hV, hQV⟩ := (hP Q hQ).2
      rcases hV with rfl | rfl
      · exact hd (disjoint_left.2 fun y hy => hQV hy)
      · exact hQV hxQ hxB

end Main

end MonotoneDimension

#print axioms MonotoneDimension.main_theorem
#print axioms MonotoneDimension.stronglyZeroDimensional_of_monotoneSelection
#print axioms MonotoneDimension.sorgenfreyWellOrderable_iff_stronglyZeroDimensional
#print axioms MonotoneDimension.problem_388_iff_question_15
#print axioms MonotoneDimension.stronglyZeroDimensional_iff_cover
