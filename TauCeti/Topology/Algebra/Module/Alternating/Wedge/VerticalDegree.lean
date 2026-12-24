/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# The degree of an alternating form along a subspace

Let `V` be a subspace of a real topological vector space `E`. An alternating form `φ` on `E` has
*vertical degree less than `p`* along `V` (`ContinuousAlternatingMap.VerticalDegreeLT`) if it
vanishes as soon as at least `p` of its arguments lie in `V`. These conditions are the steps of the
filtration of the exterior algebra attached to `V`. For a two-form, vertical degree less than two
means that `V` is isotropic, and for any form, vertical degree less than one means that the form is
horizontal: the interior product with every vector of `V` vanishes. When `V` is the tangent space of
the fibre of a fibre bundle or of the orbit of a group action, the horizontal forms are the
pointwise pullbacks from the base.

The filtration is multiplicative: if `φ` has vertical degree at most `a` and `ψ` vertical degree at
most `b`, then `φ ∧ ψ` has vertical degree at most `a + b`
(`ContinuousAlternatingMap.VerticalDegreeLT.pairedWedge`). In particular, if `V` is isotropic for a
two-form `ω`, then `ω ^ m ∧ κ` has vertical degree at most `m` for every horizontal form `κ`. On the
other hand a nonzero form of top degree does not vanish on a basis extending one of `V`, so its
vertical degree is `dim V` (`ContinuousAlternatingMap.VerticalDegreeLT.eq_zero`). Hence
`ω ^ m ∧ κ = 0` in top degree when `m < dim V`.

The file also computes the contraction of `ω ^ (m + 1) ∧ κ` with a vector `X` killed by `κ`,

`ι_X (ω ^ (m + 1) ∧ κ) = (m + 1) ι_X ω ∧ (ω ^ m ∧ κ)`

(`ContinuousAlternatingMap.wedgePow_succ_pairedWedge_apply_vecCons`), and its consequence in top
degree, for a covector `a`,

`a(X) ω ^ (m + 1) ∧ κ = (m + 1) a ∧ (ι_X ω ∧ (ω ^ m ∧ κ))`

(`ContinuousAlternatingMap.apply_mul_wedgePow_succ_pairedWedge_apply`).

## Main definitions

* `ContinuousAlternatingMap.VerticalDegreeLT`: a form vanishes when at least `p` of its arguments
  lie in a subspace.

## Main results

* `ContinuousAlternatingMap.VerticalDegreeLT.pairedWedge` and
  `ContinuousAlternatingMap.VerticalDegreeLT.wedgePow`: vertical degrees add under wedge products.
* `ContinuousAlternatingMap.VerticalDegreeLT.eq_zero`: a form of top degree and vertical degree less
  than `dim V` vanishes.
* `ContinuousAlternatingMap.apply_mul_wedgePow_succ_pairedWedge_apply`: a multiple of a top-degree
  form `ω ^ (m + 1) ∧ κ` as a wedge with a covector.

## References

* W. Greub, S. Halperin, R. Vanstone, *Connections, Curvature, and Cohomology*, Vol. II, Academic
  Press, 1973, Chapter VI (horizontal forms).
-/

public section

open Module Set

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

section Def

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {ι : Type*}

/-- An alternating form `φ` has *vertical degree less than `p`* along a subspace `V` if it vanishes
as soon as at least `p` of its arguments lie in `V`. -/
def VerticalDegreeLT (φ : E [⋀^ι]→L[ℝ] F) (V : Submodule ℝ E) (p : ℕ) : Prop :=
  ∀ v : ι → E, p ≤ {i | v i ∈ V}.ncard → φ v = 0

variable {φ : E [⋀^ι]→L[ℝ] F} {V : Submodule ℝ E} {p q : ℕ}

theorem verticalDegreeLT_iff :
    φ.VerticalDegreeLT V p ↔ ∀ v : ι → E, p ≤ {i | v i ∈ V}.ncard → φ v = 0 :=
  Iff.rfl

/-- The bound on the vertical degree may be weakened. -/
theorem VerticalDegreeLT.mono (h : φ.VerticalDegreeLT V p) (hpq : p ≤ q) :
    φ.VerticalDegreeLT V q :=
  fun v hv ↦ h v (hpq.trans hv)

/-- A form has vertical degree less than one exactly when it vanishes as soon as one of its
arguments lies in `V`, that is, when it is horizontal with respect to `V`. -/
theorem verticalDegreeLT_one_iff [Finite ι] :
    φ.VerticalDegreeLT V 1 ↔ ∀ v : ι → E, ∀ i, v i ∈ V → φ v = 0 :=
  forall_congr' fun v ↦ by
    rw [Nat.one_le_iff_ne_zero, ne_eq, ncard_eq_zero, ← ne_eq, ne_empty_iff_nonempty]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩

/-- A two-form is horizontal with respect to `V` exactly when inserting a vector of `V` in its
first argument gives zero. -/
theorem verticalDegreeLT_one_iff_two {ω : E [⋀^Fin 2]→L[ℝ] F} :
    ω.VerticalDegreeLT V 1 ↔ ∀ x ∈ V, ∀ y, ω ![x, y] = 0 := by
  rw [verticalDegreeLT_one_iff]
  refine ⟨fun h x hx y ↦ h _ 0 hx, fun h v i hi ↦ ?_⟩
  have hv : v = ![v 0, v 1] := List.ofFn_inj.mp rfl
  fin_cases i
  · rw [hv]
    exact h _ hi _
  · have hs := ω.map_swap v (show (0 : Fin 2) ≠ 1 by decide)
    have : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by ext i; fin_cases i <;> rfl
    rw [this] at hs
    exact neg_eq_zero.1 (hs.symm.trans (h _ hi _))

/-- A two-form has vertical degree less than two exactly when `V` is isotropic for it. -/
theorem verticalDegreeLT_two_iff_two {ω : E [⋀^Fin 2]→L[ℝ] F} :
    ω.VerticalDegreeLT V 2 ↔ ∀ x ∈ V, ∀ y ∈ V, ω ![x, y] = 0 := by
  refine ⟨fun h x hx y hy ↦ h _ ?_, fun h v hv ↦ ?_⟩
  · have : {i | ![x, y] i ∈ V} = univ := eq_univ_of_forall fun i ↦ by
      fin_cases i <;> assumption
    simp [this]
  · have hu : {i | v i ∈ V} = univ :=
      eq_of_subset_of_ncard_le (subset_univ _) (by simpa using hv)
    have hv : v = ![v 0, v 1] := List.ofFn_inj.mp rfl
    rw [hv]
    exact h _ (hu.symm.subset (mem_univ 0)) _ (hu.symm.subset (mem_univ 1))

/-- **Forms of top degree.** A form whose degree is at least the dimension of the space, and whose
vertical degree is less than `p ≤ dim V`, vanishes: on a basis extending one of `V` it is evaluated
at `dim V` vectors of `V`. -/
theorem VerticalDegreeLT.eq_zero [FiniteDimensional ℝ E] [Finite ι]
    (h : φ.VerticalDegreeLT V p) (hι : finrank ℝ E ≤ Nat.card ι) (hp : p ≤ finrank ℝ V) :
    φ = 0 := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let b := ((finBasis ℝ V).prod (finBasis ℝ W)).map (V.prodEquivOfIsCompl W hW)
  refine toAlternatingMap_injective (b.ext_alternating fun v hv ↦ h _ (hp.trans ?_))
  have hcard : Nat.card (Fin (finrank ℝ V) ⊕ Fin (finrank ℝ W)) ≤ Nat.card ι := by
    rwa [← finrank_eq_nat_card_basis b]
  have hbij := (Nat.bijective_iff_injective_and_card v).2
    ⟨hv, le_antisymm (Nat.card_le_card_of_injective v hv) hcard⟩
  have hsub : v ⁻¹' range Sum.inl ⊆ {i | b (v i) ∈ V} := by
    rintro i ⟨j, hj⟩
    simp [← hj, b]
  calc finrank ℝ V = (range (Sum.inl : Fin (finrank ℝ V) → _ ⊕ Fin (finrank ℝ W))).ncard := by
        rw [← image_univ, ncard_image_of_injective _ Sum.inl_injective]
        simp
    _ = (v ⁻¹' range Sum.inl).ncard :=
        (ncard_preimage_of_injective_subset_range hv (by simp [hbij.2.range_eq])).symm
    _ ≤ _ := ncard_le_ncard hsub

end Def

section Wedge

variable {F₁ F₂ F₃ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousConstSMul ℝ F₃] {k l a b : ℕ} {V : Submodule ℝ E}

/-- **Vertical degrees add under wedge products.** If `φ` has vertical degree at most `a` and `ψ`
has vertical degree at most `b`, then `φ ∧ ψ` has vertical degree at most `a + b`. -/
theorem VerticalDegreeLT.pairedWedge (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) {φ : E [⋀^Fin k]→L[ℝ] F₁}
    {ψ : E [⋀^Fin l]→L[ℝ] F₂} (hφ : φ.VerticalDegreeLT V (a + 1))
    (hψ : ψ.VerticalDegreeLT V (b + 1)) :
    (pairedWedge μ hμ φ ψ).VerticalDegreeLT V (a + b + 1) := by
  intro v hv
  rw [pairedWedge_apply, Finset.sum_eq_zero, smul_zero]
  intro s _
  -- The arguments in `V` are shared between the two factors.
  have hle : {i | v i ∈ V}.ncard ≤ {i | v (s (Fin.castAdd l i)) ∈ V}.ncard +
      {i | v (s (Fin.natAdd k i)) ∈ V}.ncard := by
    refine (ncard_le_ncard
      (t := (fun i ↦ s (Fin.castAdd l i)) '' {i | v (s (Fin.castAdd l i)) ∈ V} ∪
      (fun i ↦ s (Fin.natAdd k i)) '' {i | v (s (Fin.natAdd k i)) ∈ V}) fun i hi ↦ ?_).trans
      ((ncard_union_le _ _).trans (add_le_add (ncard_image_le) (ncard_image_le)))
    obtain ⟨j, rfl⟩ := s.surjective i
    induction j using Fin.addCases with
    | left j => exact .inl ⟨j, hi, rfl⟩
    | right j => exact .inr ⟨j, hi, rfl⟩
  rcases (by omega : a + 1 ≤ {i | v (s (Fin.castAdd l i)) ∈ V}.ncard ∨
    b + 1 ≤ {i | v (s (Fin.natAdd k i)) ∈ V}.ncard) with h | h
  · rw [hφ _ h, _root_.map_zero, _root_.zero_apply, smul_zero]
  · rw [hψ _ h, _root_.map_zero, smul_zero]

/-- If `φ` has vertical degree at most `a`, then `φ ^ m` has vertical degree at most `m a`. -/
theorem VerticalDegreeLT.wedgePow {φ : E [⋀^Fin k]→L[ℝ] ℝ} (hφ : φ.VerticalDegreeLT V (a + 1))
    (m : ℕ) : (φ.wedgePow m).VerticalDegreeLT V (m * a + 1) := by
  induction m with
  | zero =>
    intro v hv
    have : {i | v i ∈ V} = ∅ := eq_empty_of_forall_notMem fun i ↦ i.elim0
    rw [this, ncard_empty] at hv
    omega
  | succ m ih =>
    rw [wedgePow_succ, add_mul, one_mul]
    exact ih.pairedWedge _ _ hφ

/-- **Transporting the right factor along an equality of degrees.** If `A`, of degree `b`, agrees
with `c • B`, of degree `a`, up to the canonical identification `Fin a → Fin b`, then the wedge of
`φ` and `A` is `c •` the wedge of `φ` and `B`, evaluated on the correspondingly transported
tuple. -/
theorem pairedWedge_apply_of_right_eq_smul_cast (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (h : a = b)
    {A : E [⋀^Fin b]→L[ℝ] F₂} {B : E [⋀^Fin a]→L[ℝ] F₂} (c : ℝ)
    (hAB : ∀ w, A w = c • B (w ∘ Fin.cast h)) (φ : E [⋀^Fin k]→L[ℝ] F₁) (x : Fin (k + b) → E) :
    pairedWedge μ hμ φ A x = c • pairedWedge μ hμ φ B (x ∘ Fin.cast (by rw [h])) := by
  subst h
  simp only [pairedWedge_apply, hAB, map_smul, smul_comm _ c, Finset.smul_sum]
  rfl

end Wedge

section Contraction

variable {m q : ℕ}

local notation:70 φ " ⋏ " ψ:71 =>
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.continuous₂ (ContinuousLinearMap.mul ℝ ℝ)) φ ψ

/-- **Contracting `ω ^ (m + 1) ∧ κ` with a vector killed by `κ`.** If `κ` vanishes as soon as one
of its arguments is `X`, then `ι_X (ω ^ (m + 1) ∧ κ) = (m + 1) ι_X ω ∧ (ω ^ m ∧ κ)`. -/
theorem wedgePow_succ_pairedWedge_apply_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (κ : E [⋀^Fin q]→L[ℝ] ℝ) {X : E} (hκ : ∀ v i, v i = X → κ v = 0)
    (w : Fin (2 * m + 1 + q) → E) :
    (ω.wedgePow (m + 1) ⋏ κ) (Matrix.vecCons X w ∘ Fin.cast (by omega)) =
      (m + 1) * (curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ))
        (w ∘ Fin.cast (by omega)) := by
  have h : (ω.wedgePow (m + 1) ⋏ κ) (Matrix.vecCons X w ∘ Fin.cast (by omega)) =
      (curryLeftTopological (n := 2 * m + 1) (ω.wedgePow (m + 1)) X ⋏ κ) w := by
    cases q with
    | zero =>
      rw [pairedWedge_apply_zero_right, pairedWedge_apply_zero_right,
        curryLeftTopological_apply_apply]
      rfl
    | succ q =>
      have hz : curryLeftTopological κ X = 0 := by
        ext u
        rw [curryLeftTopological_apply_apply]
        exact hκ (Matrix.vecCons X u) 0 rfl
      have := curryLeftTopological_pairedWedge (k := 2 * m + 1) (l := q)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ω.wedgePow (m + 1)) κ X (w ∘ Fin.cast (by omega))
      rw [hz, pairedWedge_zero_right, FunLike.coe_zero, Pi.zero_apply, smul_zero, add_zero,
        curryLeftTopological_apply_apply] at this
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1
        funext i
        exact Fin.cases rfl (fun j ↦ rfl) i
      · rfl
  rw [h, pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * m)) ((m : ℝ) + 1)
    (fun w ↦ by rw [curryLeftTopological_apply_apply, wedgePow_succ_apply_vecCons, smul_eq_mul]),
    smul_eq_mul, pairedWedge_mul_assoc]
  rfl

/-- **A multiple of a top-degree form as a wedge with a covector.** Let `ω` be a two-form, `κ` a
form vanishing as soon as one of its arguments is `X`, and `a` a covector. If `ω ^ (m + 1) ∧ κ` has
degree at least the dimension of the space, then
`a(X) ω ^ (m + 1) ∧ κ = (m + 1) a ∧ (ι_X ω ∧ (ω ^ m ∧ κ))`: contract the vanishing form
`a ∧ ω ^ (m + 1) ∧ κ` with `X`. -/
theorem apply_mul_wedgePow_succ_pairedWedge_apply [FiniteDimensional ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (κ : E [⋀^Fin q]→L[ℝ] ℝ) {X : E}
    (hκ : ∀ v i, v i = X → κ v = 0) (hE : finrank ℝ E ≤ 2 * (m + 1) + q)
    (w : Fin (2 * (m + 1) + q) → E) :
    a ![X] * (ω.wedgePow (m + 1) ⋏ κ) w =
      (m + 1) * (a ⋏ (curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ)))
        (w ∘ Fin.cast (by omega)) := by
  -- Read `ω ^ (m + 1) ∧ κ` in degree `(2 m + 1 + q) + 1`.
  have hcast {b c : ℕ} (e : b = c) (θ : E [⋀^Fin b]→L[ℝ] ℝ) :
      ∃ ψ : E [⋀^Fin c]→L[ℝ] ℝ, ∀ u, ψ u = θ (u ∘ Fin.cast e) := by
    subst e
    exact ⟨θ, fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ := hcast (show 2 * (m + 1) + q = 2 * m + 1 + q + 1 by omega)
    (ω.wedgePow (m + 1) ⋏ κ)
  have h := curryLeftTopological_pairedWedge_add_pairedWedge_curryLeftTopological a ψ X
    (w ∘ Fin.cast (by omega))
  rw [(a ⋏ ψ).eq_zero_of_finrank_lt (by simp; omega), curryLeftTopological_zero,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, zero_add, hψ] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · have := pairedWedge_apply_of_right_eq_smul_cast
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (show 1 + (2 * m + q) = 2 * m + 1 + q by omega) ((m : ℝ) + 1)
      (A := curryLeftTopological ψ X)
      (B := curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ))
      (fun u ↦ by
        rw [curryLeftTopological_apply_apply, hψ, wedgePow_succ_pairedWedge_apply_vecCons ω κ hκ,
          smul_eq_mul]) a (w ∘ Fin.cast (by omega))
    exact this

/-- **Moving a two-form past a wedge power.** Two-forms commute with every form, so
`β ∧ (ω ^ m ∧ κ) = ω ^ m ∧ (β ∧ κ)`, up to the canonical identification of the degrees. -/
theorem pairedWedge_wedgePow_pairedWedge_left_comm (β ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (κ : E [⋀^Fin q]→L[ℝ] ℝ) (w : Fin (2 + (2 * m + q)) → E) :
    (β ⋏ (ω.wedgePow m ⋏ κ)) w =
      (ω.wedgePow m ⋏ (β ⋏ κ)) (w ∘ Fin.cast (by omega)) := by
  have h₁ := pairedWedge_mul_assoc β (ω.wedgePow m) κ (w ∘ Fin.cast (Nat.add_assoc ..))
  have h₂ := pairedWedge_mul_assoc (ω.wedgePow m) β κ (w ∘ Fin.cast (by omega))
  have hcomm : ∀ v, (β ⋏ ω.wedgePow m) v =
      (1 : ℝ) • (ω.wedgePow m ⋏ β) (v ∘ Fin.cast (Nat.add_comm (2 * m) 2)) := fun v ↦ by
    rw [pairedWedge_comm _ (fun a b ↦ mul_comm a b) β (ω.wedgePow m),
      Even.neg_one_pow ⟨2 * m, by ring⟩]
  rw [pairedWedge_apply_of_left_eq_smul_cast _ _ _ 1 hcomm, one_smul] at h₁
  exact h₁.symm.trans h₂

end Contraction

end ContinuousAlternatingMap
