/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.GenericSolution.Basic
public import TauCeti.RingTheory.Derivation.Quotient.Module
public import TauCeti.RingTheory.Derivation.TensorHom
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Bounded

/-!
# Bounded generic solutions and the maximally bounded quotient

Let `F` be an ultrametric normed field of characteristic zero with a derivation, and let `(V, D)` be
a differential module over `F`. Among the generic solutions `f : V → F⟦X⟧` of
`TauCeti.RingTheory.Derivation.GenericSolution.Basic` there are those whose values converge on the
open unit disc, and among these the *bounded* ones, whose values have bounded coefficients. The
module has *bounded solutions* when every formal solution is bounded.

The vectors killed by all bounded solutions form a differential submodule, `boundedKernel F D`,
and the quotient by it is the *maximally bounded quotient* of `V`. If the derivation of `F` is
bounded and `V` is finite-dimensional, then `boundedKernel F D` is the least differential submodule
whose quotient has bounded solutions
(`TauCeti.IsDifferentialModuleMap.hasBoundedSolutions_quotient_iff`), so every horizontal map to
a module with bounded solutions factors through the maximally bounded quotient. The dimension of
that quotient is the dimension of the space of bounded solutions.

The point is that the initial values of the bounded solutions form a differential submodule of the
dual of `V`. If `f` is a bounded solution with initial value `l`, then the formal solution with
initial value `l′ : v ↦ (l v)′ - l (D v)` has at `v` the coefficients
`(coeff n (f v))′ - coeff n (f (D v))`, which are bounded because the derivation is. Boundedness of
the derivation is only used for this step; that `boundedKernel F D` is a differential submodule
is formal.

The kernel is a kernel, not a bounded subobject: when `V` has bounded solutions it is zero.

## Main definitions

* `TauCeti.openDiscSolutions F D`, `TauCeti.boundedSolutions F D`: the generic solutions converging
  on the open unit disc, and those with bounded coefficients.
* `TauCeti.HasBoundedSolutions F D`: every formal solution is bounded.
* `TauCeti.IsDifferentialModuleMap.boundedSolutionsEquivDual`: the bounded solutions are the dual of
  the maximally bounded quotient.
* `TauCeti.IsDifferentialModuleMap.boundedSolutionsEquivOpenDiscQuotient`: the bounded solutions are
  the open-disc solutions of the maximally bounded quotient.
* `TauCeti.boundedKernel F D`: the vectors killed by every bounded solution. The maximally bounded
  quotient is `V ⧸ boundedKernel F D`, with the operator `TauCeti.boundedQuotientDifferential F D`.

## Main results

* `TauCeti.IsDifferentialModuleMap.dualDifferential_mem_map_initialValue`: the initial values of
  the bounded solutions are stable under the differential of the dual.
* `TauCeti.IsDifferentialModuleMap.hasBoundedSolutions_boundedQuotient`: the maximally bounded
  quotient has bounded solutions.
* `TauCeti.IsDifferentialModuleMap.existsUnique_boundedQuotient_lift`: its universal property.
* `TauCeti.IsDifferentialModuleMap.finrank_quotient_boundedKernel`: its dimension is that of the
  space of bounded solutions.
* `TauCeti.IsDifferentialModuleMap.boundedKernel_eq_bot_iff`: the kernel vanishes exactly for
  modules with bounded solutions.

## References

* B. Chiarellotto, N. Tsuzuki, *Log-growth filtration and Frobenius slope filtration of
  F-isocrystals at the generic and special points*, Doc. Math. 16 (2011), 33–69, Theorem 2.2.
* N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*,
  [arXiv:1910.03871v3](https://arxiv.org/abs/1910.03871v3), Definition 3.5,
  Theorem 3.12 and Definition 3.13.
-/

public section

open Module PowerSeries
open scoped Differential Nat

namespace TauCeti

/-! ### Bounded solutions -/

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
  {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {D : V →+ V} {E : W →+ W} {S : Submodule F F⟦X⟧}

variable [CharZero F] [Differential F]

variable (F D) in
/-- The generic solutions of `(V, D)` converging on the open unit disc. -/
noncomputable abbrev openDiscSolutions : Submodule F (V →ₛₗ[genericTaylor F] F⟦X⟧) :=
  genericSolutions (OnOpenDisc.submodule F 1) D

variable (F D) in
/-- The **bounded generic solutions** of `(V, D)`: the generic solutions `f` such that every value
`f v` has bounded coefficients. -/
noncomputable abbrev boundedSolutions : Submodule F (V →ₛₗ[genericTaylor F] F⟦X⟧) :=
  genericSolutions (HasGaussNorm.submodule F 1) D

/-- Bounded generic solutions converge on the open unit disc. -/
theorem boundedSolutions_le_openDiscSolutions : boundedSolutions F D ≤ openDiscSolutions F D :=
  genericSolutions_mono HasGaussNorm.submodule_le_onOpenDiscSubmodule

variable (F D) in
/-- A differential module **has bounded solutions** when each of its formal generic solutions is
bounded. -/
def HasBoundedSolutions : Prop :=
  genericSolutions ⊤ D ≤ boundedSolutions F D

/-- In a differential module with bounded solutions, every generic solution is bounded. -/
theorem HasBoundedSolutions.mem_boundedSolutions (h : HasBoundedSolutions F D)
    {f : V →ₛₗ[genericTaylor F] F⟦X⟧} (hf : f ∈ genericSolutions S D) :
    f ∈ boundedSolutions F D := by
  rw [HasBoundedSolutions, IsMemLE.le_iff_mem_imp_mem] at h
  exact h (genericSolutions_mono le_top hf)

/-- In a differential module with bounded solutions, the solutions converging on the open unit disc
are the bounded ones. -/
theorem HasBoundedSolutions.openDiscSolutions_eq_boundedSolutions (h : HasBoundedSolutions F D) :
    openDiscSolutions F D = boundedSolutions F D :=
  le_antisymm (fun _ hf ↦ h.mem_boundedSolutions hf) boundedSolutions_le_openDiscSolutions

/-- A differential module has bounded solutions exactly when every value of every formal solution
has bounded coefficients. -/
theorem hasBoundedSolutions_iff :
    HasBoundedSolutions F D ↔ ∀ f ∈ genericSolutions (⊤ : Submodule F F⟦X⟧) D, ∀ v,
      BddAbove (Set.range fun n ↦ ‖coeff n (f v)‖) := by
  rw [HasBoundedSolutions, IsMemLE.le_iff_mem_imp_mem]
  refine forall₂_congr fun f hf ↦ ?_
  rw [mem_genericSolutions_iff_top, and_iff_right hf]
  simp only [HasGaussNorm.mem_submodule_one_iff]

/-- A differential module has bounded solutions exactly when `(l (Dⁿ v) / n!)ₙ` is bounded for
every linear form `l` and every vector `v`. -/
theorem IsDifferentialModuleMap.hasBoundedSolutions_iff_forall_dual
    (hD : IsDifferentialModuleMap F D) :
    HasBoundedSolutions F D ↔ ∀ (l : Dual F V) (v : V),
      BddAbove (Set.range fun n ↦ ‖(n ! : ℚ)⁻¹ • l (D^[n] v)‖) := by
  rw [hasBoundedSolutions_iff]
  refine ⟨fun h l v ↦ by simpa using h _ (hD.formalSolution_mem l) v, fun h f hf v ↦ ?_⟩
  simpa [coeff_apply_of_mem_genericSolutions hf] using h (initialValue f) v

/-- The differential module `F` has bounded solutions exactly when the generic Taylor expansion of
every element of `F` has bounded coefficients. -/
theorem hasBoundedSolutions_deriv_iff :
    HasBoundedSolutions F ((Differential.deriv : Derivation ℤ F F) : F →+ F) ↔
      ∀ a : F, genericTaylor F a ∈ HasGaussNorm.submodule F 1 := by
  rw [isDifferentialModuleMap_deriv.hasBoundedSolutions_iff_forall_dual]
  simp only [HasGaussNorm.mem_submodule_one_iff, coeff_genericTaylor]
  refine ⟨fun h a ↦ h LinearMap.id a, fun h l a ↦ ?_⟩
  obtain ⟨C, hC⟩ := h a
  refine ⟨C * ‖l 1‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hl (x : F) : l x = x * l 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hl, ← smul_mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (norm_nonneg _)

/-- A finite-dimensional differential module has bounded solutions exactly when the space of
bounded solutions has dimension `dim_F V`. -/
theorem IsDifferentialModuleMap.hasBoundedSolutions_iff_finrank_eq [FiniteDimensional F V]
    (hD : IsDifferentialModuleMap F D) :
    HasBoundedSolutions F D ↔ finrank F (boundedSolutions F D) = finrank F V := by
  have hle : boundedSolutions F D ≤ genericSolutions ⊤ D := genericSolutions_mono le_top
  rw [← hD.finrank_genericSolutions_top]
  exact ⟨fun h ↦ by rw [hle.antisymm h], fun h ↦ (Submodule.eq_of_le_of_finrank_eq hle h).ge⟩

/-! ### The kernel of the bounded solutions -/

variable (F D) in
/-- The vectors killed by every bounded generic solution of `(V, D)`. The quotient by this
subspace is the maximally bounded quotient. -/
def boundedKernel : Submodule F V where
  carrier := {v | ∀ f ∈ boundedSolutions F D, f v = 0}
  add_mem' hv hw f hf := by rw [map_add, hv f hf, hw f hf, add_zero]
  zero_mem' f _ := map_zero f
  smul_mem' a v hv f hf := by rw [LinearMap.map_smulₛₗ, hv f hf, smul_zero]

/-- Membership in `boundedKernel F D`: every bounded solution kills the vector. -/
theorem mem_boundedKernel {v : V} :
    v ∈ boundedKernel F D ↔ ∀ f ∈ boundedSolutions F D, f v = 0 :=
  Iff.rfl

/-- The kernel of the bounded solutions is a differential submodule. -/
theorem map_mem_boundedKernel {v : V} (hv : v ∈ boundedKernel F D) : D v ∈ boundedKernel F D :=
  fun f hf ↦ by rw [← (mem_genericSolutions.1 hf v).2, hv f hf, map_zero]

/-- A horizontal map carries the kernel of the bounded solutions into the kernel of the bounded
solutions. -/
theorem boundedKernel_le_comap {g : V →ₗ[F] W} (hg : ∀ v, g (D v) = E (g v)) :
    boundedKernel F D ≤ (boundedKernel F E).comap g :=
  fun v hv f hf ↦ by
    rw [← coe_genericSolutionsComp_apply g hg ⟨f, hf⟩ v]
    exact mem_boundedKernel.1 hv _ (Subtype.property _)

/-- A module whose solutions are bounded has no nonzero vector killed by them. -/
theorem IsDifferentialModuleMap.boundedKernel_eq_bot (hD : IsDifferentialModuleMap F D)
    (h : HasBoundedSolutions F D) : boundedKernel F D = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ (forall_dual_apply_eq_zero_iff F v).1 fun l ↦ ?_
  rw [← hD.constantCoeff_formalSolution l v,
    hv _ (h.mem_boundedSolutions (hD.formalSolution_mem l)), map_zero]

/-- A horizontal map to a module with bounded solutions kills `boundedKernel F D`. -/
theorem IsDifferentialModuleMap.boundedKernel_le_ker (hE : IsDifferentialModuleMap F E)
    (h : HasBoundedSolutions F E) {g : V →ₗ[F] W} (hg : ∀ v, g (D v) = E (g v)) :
    boundedKernel F D ≤ LinearMap.ker g := by
  simpa [hE.boundedKernel_eq_bot h] using boundedKernel_le_comap hg

namespace IsDifferentialModuleMap

variable (hD : IsDifferentialModuleMap F D)

include hD

/-- **The initial values of the bounded solutions form a differential submodule of the dual**, if
the derivation of `F` is bounded. -/
theorem dualDifferential_mem_map_initialValue (hF : ∃ C, ∀ a : F, ‖a′‖ ≤ C * ‖a‖) {l : Dual F V}
    (hl : l ∈ (boundedSolutions F D).map initialValue) :
    hD.dualDifferential l ∈ (boundedSolutions F D).map initialValue := by
  obtain ⟨f, hf, rfl⟩ := hl
  refine ⟨hD.formalSolution (hD.dualDifferential (initialValue f)),
    mem_genericSolutions_iff_top.2 ⟨hD.formalSolution_mem _, fun v ↦ ?_⟩, by simp⟩
  obtain ⟨C, hC⟩ := hF
  obtain ⟨A, hA⟩ := HasGaussNorm.mem_submodule_one_iff.1 (mem_genericSolutions.1 hf v).1
  obtain ⟨A', hA'⟩ := HasGaussNorm.mem_submodule_one_iff.1 (mem_genericSolutions.1 hf (D v)).1
  refine HasGaussNorm.mem_submodule_one_iff.2 ⟨|C| * A + A', Set.forall_mem_range.2 fun n ↦ ?_⟩
  have hcoeff : coeff n (hD.formalSolution (hD.dualDifferential (initialValue f)) v) =
      (coeff n (f v))′ - coeff n (f (D v)) := by
    have hcomm : D^[n] (D v) = D (D^[n] v) := (Function.Commute.refl D).iterate_left n v
    simp only [coeff_formalSolution, dualDifferential_apply, initialValue_apply, smul_sub,
      coeff_apply_of_mem_genericSolutions hf, hcomm, map_rat_smul]
  rw [hcoeff]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hA' ⟨n, rfl⟩))
  exact ((hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hA ⟨n, rfl⟩) (abs_nonneg C))

/-- If the derivation of `F` is bounded, a vector is killed by the bounded solutions as soon as it
is killed by their initial values: `boundedKernel F D` is the common annihilator of these. -/
theorem boundedKernel_eq_dualCoannihilator (hF : ∃ C, ∀ a : F, ‖a′‖ ≤ C * ‖a‖) :
    boundedKernel F D = ((boundedSolutions F D).map initialValue).dualCoannihilator := by
  ext v
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · rintro hv _ ⟨f, hf, rfl⟩
    rw [initialValue_apply, hv f hf, map_zero]
  · intro hv f hf
    -- The annihilator is stable under `D`, so all coefficients of `f v` vanish.
    have hiter (n : ℕ) : ∀ l ∈ (boundedSolutions F D).map initialValue, l (D^[n] v) = 0 := by
      induction n with
      | zero => exact hv
      | succ n ih =>
        intro l hl
        have := ih _ (hD.dualDifferential_mem_map_initialValue hF hl)
        rwa [dualDifferential_apply, ih l hl, map_zero, zero_sub, neg_eq_zero,
          ← Function.iterate_succ_apply' D] at this
    ext n
    rw [coeff_apply_of_mem_genericSolutions hf, ← initialValue_apply,
      hiter n _ (Submodule.mem_map_of_mem hf), smul_zero, map_zero]

/-! ### The maximally bounded quotient -/

/-- **`boundedKernel F D` is the least differential submodule whose quotient has bounded
solutions**: over a field with bounded derivation, the quotient of a finite-dimensional
differential module by a differential submodule `N` has bounded solutions exactly when `N`
contains `boundedKernel F D`. -/
theorem hasBoundedSolutions_quotient_iff [FiniteDimensional F V]
    (hF : ∃ C, ∀ a : F, ‖a′‖ ≤ C * ‖a‖) {N : Submodule F V} (hN : ∀ v ∈ N, D v ∈ N) :
    HasBoundedSolutions F (quotientDifferential D N hN) ↔ boundedKernel F D ≤ N := by
  have hmk := mkQ_apply_eq_quotientDifferential_mkQ hN
  refine ⟨fun h ↦ by simpa using (hD.quotient hN).boundedKernel_le_ker h hmk, fun h ↦ ?_⟩
  rw [HasBoundedSolutions, IsMemLE.le_iff_mem_imp_mem]
  intro f hf
  -- The pullback of `f` to `V` has initial value killing `boundedKernel F D`, so it is bounded by
  -- finite-dimensional duality.
  let f' := genericSolutionsComp ⊤ N.mkQ hmk ⟨f, hf⟩
  have hf'v (v : V) : f'.val v = f (N.mkQ v) := coe_genericSolutionsComp_apply _ hmk _ v
  have hf' : initialValue f'.val ∈ (boundedSolutions F D).map initialValue := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := (boundedSolutions F D).map initialValue), ← hD.boundedKernel_eq_dualCoannihilator hF,
      Submodule.mem_dualAnnihilator]
    intro v hv
    rw [initialValue_apply, hf'v, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).2 (h hv), map_zero, map_zero]
  obtain ⟨g, hg, hgf⟩ := hf'
  have hfg : g = f'.val := eq_of_initialValue_eq hg f'.property hgf
  refine mem_genericSolutions_iff_top.2 ⟨hf, fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := N.mkQ_surjective x
  rw [← hf'v, ← hfg]
  exact (mem_genericSolutions.1 hg v).1

end IsDifferentialModuleMap

variable (F D) in
/-- The operator induced by `D` on the **maximally bounded quotient** `V ⧸ boundedKernel F D`. -/
def boundedQuotientDifferential : V ⧸ boundedKernel F D →+ V ⧸ boundedKernel F D :=
  quotientDifferential D (boundedKernel F D) fun _ ↦ map_mem_boundedKernel

@[simp]
theorem boundedQuotientDifferential_mk (v : V) :
    boundedQuotientDifferential F D (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D v) :=
  quotientDifferential_mk _ v

/-- The projection to the maximally bounded quotient is horizontal. -/
theorem mkQ_apply_eq_boundedQuotientDifferential_mkQ (v : V) :
    (boundedKernel F D).mkQ (D v) = boundedQuotientDifferential F D ((boundedKernel F D).mkQ v) :=
  mkQ_apply_eq_quotientDifferential_mkQ _ v

/-- The bounded solutions of `V` are those of its maximally bounded quotient. -/
noncomputable def boundedSolutionsQuotientEquiv :
    boundedSolutions F (boundedQuotientDifferential F D) ≃ₗ[F] boundedSolutions F D :=
  LinearEquiv.ofBijective (genericSolutionsComp (HasGaussNorm.submodule F 1) (boundedKernel F D).mkQ
      mkQ_apply_eq_boundedQuotientDifferential_mkQ)
    ⟨genericSolutionsComp_injective _ (Submodule.mkQ_surjective _), fun f ↦ by
      refine ⟨⟨(boundedKernel F D).liftQ f.val fun v hv ↦
        LinearMap.mem_ker.2 (mem_boundedKernel.1 hv _ f.property),
        mem_genericSolutions.2 fun x ↦ ?_⟩, Subtype.ext <| LinearMap.ext fun v ↦ ?_⟩
      · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [boundedQuotientDifferential_mk, Submodule.liftQ_apply, Submodule.liftQ_apply]
        exact mem_genericSolutions.1 f.property v
      · rw [coe_genericSolutionsComp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]⟩

@[simp]
theorem coe_boundedSolutionsQuotientEquiv_apply
    (f : boundedSolutions F (boundedQuotientDifferential F D)) (v : V) :
    (boundedSolutionsQuotientEquiv f).val v = f.val (Submodule.Quotient.mk v) :=
  coe_genericSolutionsComp_apply _ _ f v

@[simp]
theorem coe_boundedSolutionsQuotientEquiv_symm_apply_mk (f : boundedSolutions F D) (v : V) :
    (boundedSolutionsQuotientEquiv.symm f).val (Submodule.Quotient.mk v) = f.val v := by
  rw [← coe_boundedSolutionsQuotientEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The map of maximally bounded quotients induced by a horizontal map. -/
def boundedQuotientMap (g : V →ₗ[F] W) (hg : ∀ v, g (D v) = E (g v)) :
    V ⧸ boundedKernel F D →ₗ[F] W ⧸ boundedKernel F E :=
  Submodule.mapQ _ _ g (boundedKernel_le_comap hg)

@[simp]
theorem boundedQuotientMap_mk (g : V →ₗ[F] W) (hg : ∀ v, g (D v) = E (g v)) (v : V) :
    boundedQuotientMap g hg (Submodule.Quotient.mk v) = Submodule.Quotient.mk (g v) :=
  (rfl)

/-- The identity induces the identity on the maximally bounded quotient. -/
@[simp]
theorem boundedQuotientMap_id :
    boundedQuotientMap (F := F) (D := D) (E := D) LinearMap.id (fun _ ↦ rfl) = LinearMap.id := by
  ext v
  simp

/-- The map of maximally bounded quotients induced by a composite is the composite of the induced
maps. -/
theorem boundedQuotientMap_comp {X : Type*} [AddCommGroup X] [Module F X] {G : X →+ X}
    (g : V →ₗ[F] W) (hg : ∀ v, g (D v) = E (g v)) (g' : W →ₗ[F] X)
    (hg' : ∀ w, g' (E w) = G (g' w)) :
    boundedQuotientMap (g' ∘ₗ g) (fun v ↦ by simp [hg, hg']) =
      boundedQuotientMap g' hg' ∘ₗ boundedQuotientMap g hg := by
  ext v
  simp

/-- The induced map of maximally bounded quotients is horizontal. -/
theorem boundedQuotientMap_boundedQuotientDifferential (g : V →ₗ[F] W)
    (hg : ∀ v, g (D v) = E (g v)) (x : V ⧸ boundedKernel F D) :
    boundedQuotientMap g hg (boundedQuotientDifferential F D x) =
      boundedQuotientDifferential F E (boundedQuotientMap g hg x) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [hg]

/-- A surjective horizontal map induces a surjection of maximally bounded quotients. -/
theorem boundedQuotientMap_surjective {g : V →ₗ[F] W} (hg : ∀ v, g (D v) = E (g v))
    (hs : Function.Surjective g) : Function.Surjective (boundedQuotientMap g hg) := by
  intro y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨v, rfl⟩ := hs w
  exact ⟨Submodule.Quotient.mk v, by simp⟩

namespace IsDifferentialModuleMap

/-- The maximally bounded quotient is a differential module. -/
theorem boundedQuotient (hD : IsDifferentialModuleMap F D) :
    IsDifferentialModuleMap F (boundedQuotientDifferential F D) :=
  hD.quotient _

/-- **The universal property of the maximally bounded quotient**: a horizontal map to a module with
bounded solutions factors uniquely through it, and the factorization is horizontal. -/
theorem existsUnique_boundedQuotient_lift (hE : IsDifferentialModuleMap F E)
    (h : HasBoundedSolutions F E) {g : V →ₗ[F] W} (hg : ∀ v, g (D v) = E (g v)) :
    ∃! g' : V ⧸ boundedKernel F D →ₗ[F] W, g' ∘ₗ (boundedKernel F D).mkQ = g ∧
      ∀ x, g' (boundedQuotientDifferential F D x) = E (g' x) := by
  refine ⟨(boundedKernel F D).liftQ g (hE.boundedKernel_le_ker h hg),
    ⟨Submodule.liftQ_mkQ _ _ _, fun x ↦ ?_⟩, fun g' hg' ↦ Submodule.linearMap_qext _ ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [hg]
  · rw [hg'.1, Submodule.liftQ_mkQ]

variable [FiniteDimensional F V] (hD : IsDifferentialModuleMap F D)
  (hF : ∃ C, ∀ a : F, ‖a′‖ ≤ C * ‖a‖)

include hD hF

/-- **The maximally bounded quotient has bounded solutions.** -/
theorem hasBoundedSolutions_boundedQuotient :
    HasBoundedSolutions F (boundedQuotientDifferential F D) :=
  (hD.hasBoundedSolutions_quotient_iff hF _).2 le_rfl

/-- The maximally bounded quotient of the maximally bounded quotient is itself. -/
theorem boundedKernel_boundedQuotient : boundedKernel F (boundedQuotientDifferential F D) = ⊥ :=
  hD.boundedQuotient.boundedKernel_eq_bot (hD.hasBoundedSolutions_boundedQuotient hF)

/-- **The bounded solutions are the dual of the maximally bounded quotient**, through their initial
values. -/
noncomputable def boundedSolutionsEquivDual :
    boundedSolutions F D ≃ₗ[F] Dual F (V ⧸ boundedKernel F D) :=
  boundedSolutionsQuotientEquiv.symm ≪≫ₗ
    LinearEquiv.ofEq _ _ ((genericSolutions_mono le_top).antisymm
      (hD.hasBoundedSolutions_boundedQuotient hF)) ≪≫ₗ
    hD.boundedQuotient.formalSolutionsEquivDual

@[simp]
theorem boundedSolutionsEquivDual_apply_mk (f : boundedSolutions F D) (v : V) :
    hD.boundedSolutionsEquivDual hF f (Submodule.Quotient.mk v) = constantCoeff (f.val v) := by
  simp [boundedSolutionsEquivDual]

@[simp]
theorem constantCoeff_boundedSolutionsEquivDual_symm_apply (l : Dual F (V ⧸ boundedKernel F D))
    (v : V) :
    constantCoeff (((hD.boundedSolutionsEquivDual hF).symm l).val v) =
      l (Submodule.Quotient.mk v) := by
  rw [← hD.boundedSolutionsEquivDual_apply_mk hF, LinearEquiv.apply_symm_apply]

/-- **The bounded solutions are the open-disc solutions of the maximally bounded quotient**: every
solution of the quotient is bounded, and the bounded solutions of `V` factor through it. -/
noncomputable def boundedSolutionsEquivOpenDiscQuotient :
    boundedSolutions F D ≃ₗ[F] openDiscSolutions F (boundedQuotientDifferential F D) :=
  boundedSolutionsQuotientEquiv.symm ≪≫ₗ
    LinearEquiv.ofEq _ _
      (hD.hasBoundedSolutions_boundedQuotient hF).openDiscSolutions_eq_boundedSolutions.symm

@[simp]
theorem coe_boundedSolutionsEquivOpenDiscQuotient_apply_mk (f : boundedSolutions F D) (v : V) :
    (hD.boundedSolutionsEquivOpenDiscQuotient hF f).val (Submodule.Quotient.mk v) = f.val v := by
  simp [boundedSolutionsEquivOpenDiscQuotient]

@[simp]
theorem coe_boundedSolutionsEquivOpenDiscQuotient_symm_apply
    (g : openDiscSolutions F (boundedQuotientDifferential F D)) (v : V) :
    ((hD.boundedSolutionsEquivOpenDiscQuotient hF).symm g).val v =
      g.val (Submodule.Quotient.mk v) := by
  rw [← hD.coe_boundedSolutionsEquivOpenDiscQuotient_apply_mk hF, LinearEquiv.apply_symm_apply]

/-- **The dimension of the maximally bounded quotient is that of the space of bounded
solutions.** -/
theorem finrank_quotient_boundedKernel :
    finrank F (V ⧸ boundedKernel F D) = finrank F (boundedSolutions F D) := by
  rw [(hD.boundedSolutionsEquivDual hF).finrank_eq, Subspace.dual_finrank_eq]

/-- The kernel of the bounded solutions vanishes exactly for modules with bounded solutions. -/
theorem boundedKernel_eq_bot_iff : boundedKernel F D = ⊥ ↔ HasBoundedSolutions F D := by
  refine ⟨fun h ↦ hD.hasBoundedSolutions_iff_finrank_eq.2 ?_, hD.boundedKernel_eq_bot⟩
  rw [← hD.finrank_quotient_boundedKernel hF, h]
  exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq

end IsDifferentialModuleMap

end TauCeti
