/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.Solutions
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.NormalSubfield.Basic

/-!
# Descent of exact period solutions

Fontaine's integral equations can be tested after embedding a valued field into a larger
one. The image consists exactly of solutions whose coordinates belong to the smaller field.
In a Galois extension these are the tuples fixed by the subgroup fixing the smaller field.
This argument takes place **before** reduction, avoiding descent of fixed classes through
a valuation quotient.

For a Galois-invariant valuation ring and coefficient matrix, `exactPeriodSolutionsPerm`
records the permutation action. When the ambient solution set is finite, the smaller field
has as many solutions as the ambient field exactly when it contains the fixed field of
the kernel of this action, or equivalently admits an embedding of that field.
No completeness of the smaller field or additive structure on solutions is required.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z* (1993), §3.6, Lemma 3.
-/

public section

namespace Valuation

open IntermediateField

variable {E F : Type*} [Field E] [Field F] {Γ Δ : Type*}
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
  {v : Valuation E Γ} {u : Valuation F Δ} {ι : Type*} [Fintype ι]
  {p : ℕ} {w : ι → ℕ} {L : Matrix ι ι v.integer} {M : Matrix ι ι u.integer}

section Map

variable (f : E →+* F) (hf : ∀ a ∈ v.integer, f a ∈ u.integer)
  (hL : ∀ s t, f (L s t) = (M s t : F))

include hL in
/-- The integral equations are reflected as well as preserved under a field embedding. -/
theorem mem_exactPeriodSolutions_iff_of_map {x : ι → v.integer} {y : ι → u.integer}
    (hxy : ∀ t, f (x t) = (y t : F)) :
    x ∈ v.exactPeriodSolutions p w L ↔ y ∈ u.exactPeriodSolutions p w M := by
  simp only [mem_exactPeriodSolutions, ← Subtype.coe_inj (p := fun a => a ∈ v.integer),
    ← Subtype.coe_inj (p := fun a => a ∈ u.integer)]
  refine forall_congr' fun t => ?_
  rw [← f.injective.eq_iff]
  simp [hxy, hL]

/-- Apply a field embedding coordinatewise, with the coefficient lifts matched in the
ambient field. The embedding need only preserve integrality. -/
def mapExactPeriodSolutions :
    v.exactPeriodSolutions p w L ↪ u.exactPeriodSolutions p w M where
  toFun x := ⟨fun t => ⟨f (x.val t), hf _ (x.val t).property⟩,
    (mem_exactPeriodSolutions_iff_of_map f hL (fun _ => rfl)).1 x.property⟩
  inj' := by
    intro x y h
    exact Subtype.ext (funext fun t => Subtype.ext (f.injective
      (congrArg (fun z : u.exactPeriodSolutions p w M => (z.val t : F)) h)))

@[simp]
theorem mapExactPeriodSolutions_apply (x : v.exactPeriodSolutions p w L) (t : ι) :
    ((mapExactPeriodSolutions f hf hL x).val t : F) = f (x.val t) := (rfl)

include hf hL in
/-- The ambient finite solution count bounds the count over the source field. -/
theorem natCard_exactPeriodSolutions_le [Finite (u.exactPeriodSolutions p w M)] :
    Nat.card (v.exactPeriodSolutions p w L) ≤ Nat.card (u.exactPeriodSolutions p w M) :=
  Nat.card_le_card_of_injective _ (mapExactPeriodSolutions f hf hL).injective

/-- A tuple descends precisely when its coordinates do. -/
theorem mem_range_mapExactPeriodSolutions
    (hf : ∀ a, f a ∈ u.integer ↔ a ∈ v.integer) (y : u.exactPeriodSolutions p w M) :
    y ∈ Set.range (mapExactPeriodSolutions f (fun a => (hf a).2) hL) ↔
      ∀ t, (y.val t : F) ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩ t
    exact ⟨_, mapExactPeriodSolutions_apply f (fun a => (hf a).2) hL x t |>.symm⟩
  · intro hy
    choose a ha using hy
    let x : ι → v.integer := fun t => ⟨a t, (hf _).1 (ha t ▸ (y.val t).property)⟩
    have hx : ∀ t, f (x t) = (y.val t : F) := ha
    refine ⟨⟨x, (mem_exactPeriodSolutions_iff_of_map f hL hx).2 y.property⟩, ?_⟩
    ext t
    exact (mapExactPeriodSolutions_apply _ _ _ _ t).trans (hx t)

end Map

section Galois

variable {K : Type*} [Field K] [Algebra K F]
  (hu : ∀ σ : F ≃ₐ[K] F, ∀ a ∈ u.integer, σ a ∈ u.integer)
  (hM : ∀ (σ : F ≃ₐ[K] F) s t, σ (M s t) = (M s t : F))

/-- The Galois action on exact tuples for invariant coefficient lifts. -/
def exactPeriodSolutionsPerm :
    (F ≃ₐ[K] F) →* Equiv.Perm (u.exactPeriodSolutions p w M) where
  toFun σ :=
    -- The embedding stores the image as a subtype pair, so projecting twice reduces
    -- the inverse and multiplication laws to the field automorphism laws.
    { toFun := mapExactPeriodSolutions σ.toAlgHom.toRingHom (hu σ) (hM σ)
      invFun := mapExactPeriodSolutions σ.symm.toAlgHom.toRingHom (hu σ.symm)
        (hM σ.symm)
      left_inv := fun x => Subtype.ext (funext fun t => Subtype.ext (σ.symm_apply_apply _))
      right_inv := fun x => Subtype.ext (funext fun t => Subtype.ext (σ.apply_symm_apply _)) }
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

@[simp]
theorem exactPeriodSolutionsPerm_apply (σ : F ≃ₐ[K] F) (x : u.exactPeriodSolutions p w M)
    (t : ι) :
    ((exactPeriodSolutionsPerm hu hM σ x).val t : F) = σ (x.val t) := (rfl)

/-- An automorphism belongs to the kernel iff it fixes every solution coordinate. -/
theorem mem_ker_exactPeriodSolutionsPerm (σ : F ≃ₐ[K] F) :
    σ ∈ (exactPeriodSolutionsPerm (p := p) (w := w) hu hM).ker ↔
      ∀ (x : u.exactPeriodSolutions p w M) t, σ (x.val t) = (x.val t : F) := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  exact forall_congr' fun x => by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun t => ?_
    rw [Subtype.ext_iff, exactPeriodSolutionsPerm_apply, Equiv.Perm.one_apply]

/-- The kernel field is generated by the coordinates of all exact solutions. -/
theorem fixedField_ker_exactPeriodSolutionsPerm [IsGalois K F] :
    fixedField (exactPeriodSolutionsPerm (p := p) (w := w) hu hM).ker =
      adjoin K (Set.range fun z : u.exactPeriodSolutions p w M × ι => (z.1.val z.2 : F)) := by
  rw [← fixedField_iInf_stabilizer_eq_adjoin_range]
  congr 1
  ext σ
  simp only [mem_ker_exactPeriodSolutionsPerm, Subgroup.mem_iInf, Prod.forall,
    MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

variable [Algebra K E] (f : E →ₐ[K] F)
  (hf : ∀ a, f a ∈ u.integer ↔ a ∈ v.integer)
  (hL : ∀ s t, f (L s t) = (M s t : F))

/-- Over a Galois extension, descent amounts to invariance under the subgroup fixing the
image of the source field. This needs no Galois invariance of the entire solution set. -/
theorem mem_range_mapExactPeriodSolutions_iff_fixed [IsGalois K F]
    (y : u.exactPeriodSolutions p w M) :
    y ∈ Set.range (mapExactPeriodSolutions f.toRingHom (fun a => (hf a).2) hL) ↔
      ∀ σ ∈ f.fieldRange.fixingSubgroup, ∀ t, σ (y.val t) = (y.val t : F) := by
  rw [mem_range_mapExactPeriodSolutions f.toRingHom hL hf]
  have h : ∀ z : F, z ∈ Set.range f.toRingHom ↔
      ∀ σ ∈ f.fieldRange.fixingSubgroup, σ z = z := by
    intro z
    rw [← mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]
    exact AlgHom.mem_fieldRange'.symm
  simp only [h]
  exact ⟨fun H σ hσ t => H t σ hσ, fun H t σ hσ => H σ hσ t⟩

variable [IsGalois K F] [Finite (u.exactPeriodSolutions p w M)]

include hf hL in
/-- The ambient solution count is attained exactly over fields containing the field cut out
by the permutation action on exact tuples. -/
theorem natCard_exactPeriodSolutions_eq_iff_fixedField_le :
    Nat.card (v.exactPeriodSolutions p w L) = Nat.card (u.exactPeriodSolutions p w M) ↔
      fixedField (exactPeriodSolutionsPerm (p := p) (w := w) hu hM).ker ≤ f.fieldRange := by
  let e := mapExactPeriodSolutions (p := p) (w := w) f.toRingHom (fun a => (hf a).2) hL
  have he : Nat.card (v.exactPeriodSolutions p w L) = Nat.card (u.exactPeriodSolutions p w M) ↔
      Function.Surjective e := by
    simpa [Function.Bijective, e.injective] using (Nat.bijective_iff_injective_and_card e).symm
  rw [he, fixedField_ker_exactPeriodSolutionsPerm, adjoin_le_iff, Set.range_subset_iff]
  simp only [Prod.forall, SetLike.mem_coe, AlgHom.mem_fieldRange']
  exact forall_congr' fun y => mem_range_mapExactPeriodSolutions f.toRingHom hL hf y

include hf hL in
/-- Intrinsic version of the counting criterion: the kernel field need only admit a
`K`-embedding into the source. -/
theorem natCard_exactPeriodSolutions_eq_iff_nonempty_algHom :
    Nat.card (v.exactPeriodSolutions p w L) = Nat.card (u.exactPeriodSolutions p w M) ↔
      Nonempty (fixedField (exactPeriodSolutionsPerm (p := p) (w := w) hu hM).ker →ₐ[K] E) := by
  rw [natCard_exactPeriodSolutions_eq_iff_fixedField_le hu hM f hf hL]
  constructor
  · exact fun h => ⟨f.equivFieldRange.symm.toAlgHom.comp (inclusion h)⟩
  · rintro ⟨g⟩
    exact le_of_algHom_of_normal le_rfl (f.equivFieldRange.toAlgHom.comp g)

end Galois

end Valuation
