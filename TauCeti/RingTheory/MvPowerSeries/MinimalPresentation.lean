/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.MvPowerSeries.RelativeCotangent
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.MvPowerSeries.Surjective

/-!
# Minimal relative presentations of complete local algebras

Let `A` be a local ring with maximal ideal `𝔪_A` and `B` a local `A`-algebra with residue field
`k`. A surjective `A`-algebra homomorphism `q : S = A⟦X_i : i ∈ σ⟧ → B` is a
*minimal relative presentation* of `B` when its kernel `J` lies in `𝔪_S ^ 2 + 𝔪_A S`. Minimality is
the statement that `q` induces an isomorphism of relative cotangent spaces
`𝔪_S ⧸ (𝔪_S ^ 2 + 𝔪_A S) ≃ 𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`; for finitely many variables the first of
these has the classes of the variables as a basis. In finitely many variables, minimality is
therefore equivalent to the classes of the images `q (X i)` forming a basis of the relative
cotangent space of `B`, and to the number of variables being the dimension `d` of that space.
Every presentation in finitely many variables has at least `d` variables.

Conversely, if `A` is precomplete for `𝔪_A`, `B` is a complete Noetherian local ring and `A` maps
onto `k`, then lifts `b_i ∈ 𝔪_B` of any basis of the relative cotangent space of `B` are the images
of the variables of a minimal relative presentation `A⟦X_1, …, X_d⟧ → B`. The presentation depends
on the lifts; only its number of variables, `d`, is determined by `B`.

The relative condition matters: for a complete discrete valuation ring `O` with residue field `k`,
the quotient map `O → k` is a minimal relative presentation in no variables, although its kernel
`(π)` is not contained in `𝔪_O ^ 2`.

These presentations are where the counting of equations of a complete local `A`-algebra, such as a
deformation ring, starts: the relations of `B` are the kernel `J` of a minimal presentation, and
the number of variables is the dimension of the relative cotangent space, whose dual is the
tangent space `Der_A(B, k)` when `A` maps onto `k`
(`IsLocalRing.RelativeCotangentSpace.derivationEquivDual`).

## Main definitions

* `AlgHom.IsMinimalPresentation q`: the homomorphism `q : A⟦X⟧ → B` is surjective with kernel in
  `𝔪_S ^ 2 + 𝔪_A S`.
* `AlgHom.IsMinimalPresentation.relativeCotangentBasis`: for a minimal presentation in finitely
  many variables, the basis of the relative cotangent space of `B` given by the classes of the
  images of the variables.

## Main results

* `AlgHom.isMinimalPresentation_iff_bijective_relativeCotangentSpaceMap`: a surjection `q` is
  minimal exactly when it induces an isomorphism of relative cotangent spaces.
* `AlgHom.IsMinimalPresentation.linearIndependent`: for a minimal presentation the classes of the
  `q (X i)` in the relative cotangent space of `B` are linearly independent.
* `AlgHom.isMinimalPresentation_iff_linearIndependent`: a surjection `q` in finitely many
  variables is minimal exactly when the classes of the `q (X i)` are linearly independent.
* `AlgHom.IsMinimalPresentation.card_eq_finrank`: a minimal presentation in finitely many
  variables has as many variables as the dimension of the relative cotangent space of `B`.
* `AlgHom.finrank_relativeCotangentSpace_le_card`: a presentation in finitely many variables has
  at least as many variables as the dimension of the relative cotangent space.
* `AlgHom.isMinimalPresentation_iff_card_eq_finrank`: a presentation in finitely many variables is
  minimal exactly when it has as many variables as that dimension.
* `MvPowerSeries.exists_isMinimalPresentation_of_basis`: lifts of a basis of the relative
  cotangent space of a complete Noetherian local algebra are the images of the variables of a
  minimal relative presentation.
* `MvPowerSeries.exists_isMinimalPresentation`: a complete Noetherian local algebra has a minimal
  relative presentation in `d` variables, `d` the dimension of its relative cotangent space.

## References

* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222,
  Notation 2.6 and the proof of Theorem 2.11.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178
  (2009), §2.1 and Lemma 4.4.
* [Stacks Project, Tag 06GZ](https://stacks.math.columbia.edu/tag/06GZ): surjectivity of a map of
  complete local rings is detected on relative cotangent spaces.
-/

public section

open IsLocalRing MvPowerSeries

namespace AlgHom

variable {σ A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]

/-- An `A`-algebra homomorphism `q : S = A⟦X_i : i ∈ σ⟧ → B` is a **minimal relative
presentation** of `B` if it is surjective and its kernel lies in `𝔪_S ^ 2 + 𝔪_A S`. For a
surjection onto a local ring this says that `q` induces an isomorphism of relative cotangent
spaces (`AlgHom.isMinimalPresentation_iff_bijective_relativeCotangentSpaceMap`). -/
structure IsMinimalPresentation (q : MvPowerSeries σ A →ₐ[A] B) : Prop where
  /-- A minimal presentation is surjective. -/
  surjective : Function.Surjective q
  /-- The kernel of a minimal presentation lies in `𝔪_S ^ 2 + 𝔪_A S`. -/
  ker_le : RingHom.ker q.toRingHom ≤
    maximalIdeal (MvPowerSeries σ A) ^ 2 ⊔ (maximalIdeal A).map (algebraMap A (MvPowerSeries σ A))

variable [IsLocalRing B] {q : MvPowerSeries σ A →ₐ[A] B}

/-- A surjection from a power series ring over a local ring onto a local ring sends each variable
into the maximal ideal. -/
theorem map_X_mem_maximalIdeal_of_surjective (hq : Function.Surjective q) (i : σ) :
    q (X i) ∈ maximalIdeal B := by
  rw [← map_maximalIdeal_of_surjective q.toRingHom hq]
  exact Ideal.mem_map_of_mem _ (X_mem_maximalIdeal i)

/-- **Minimality on relative cotangent spaces.** A surjection `q : A⟦X⟧ → B` is a minimal
relative presentation exactly when the induced map of relative cotangent spaces
`𝔪_S ⧸ (𝔪_S ^ 2 + 𝔪_A S) → 𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)` is bijective. -/
theorem isMinimalPresentation_iff_bijective_relativeCotangentSpaceMap
    [IsLocalHom q.toRingHom] (hq : Function.Surjective q) :
    q.IsMinimalPresentation ↔ Function.Bijective
      (relativeCotangentSpaceMap (RingHom.id A) q.toRingHom q.commutes) := by
  rw [Function.Bijective, relativeCotangentSpaceMap_injective_iff hq q.commutes]
  exact ⟨fun h ↦ ⟨h.ker_le, relativeCotangentSpaceMap_surjective _ q.commutes hq⟩,
    fun h ↦ ⟨hq, h.1⟩⟩

/-- For a surjection `q : A⟦X⟧ → B` in finitely many variables, the classes of the images of the
variables span the relative cotangent space of `B`. -/
theorem span_range_toRelativeCotangentSpace_map_X [_root_.Finite σ]
    (hq : Function.Surjective q) :
    Submodule.span (ResidueField B) (Set.range fun i ↦
      toRelativeCotangentSpace A B ⟨q (X i), map_X_mem_maximalIdeal_of_surjective hq i⟩) = ⊤ := by
  rw [span_range_toRelativeCotangentSpace_eq_top_iff]
  dsimp only
  have hC : q.toRingHom.comp C = algebraMap A B := RingHom.ext q.commutes
  -- The maximal ideal of `B` is the image of `𝔪_S = 𝔪_A S + (X_i)ᵢ`.
  refine (map_maximalIdeal_of_surjective q.toRingHom hq).symm.trans_le ?_
  rw [maximalIdeal_eq_map_C_sup_span_range_X, Ideal.map_sup, Ideal.map_map, hC, Ideal.map_span,
    ← Set.range_comp]
  exact sup_le_sup_right le_sup_right _

/-- The map of relative cotangent spaces induced by a surjection `q : A⟦X⟧ → B` sends the class
of the variable `X i` to the class of `q (X i)`. -/
private theorem relativeCotangentSpaceMap_toRelativeCotangentSpace_X [IsLocalHom q.toRingHom]
    (hq : Function.Surjective q) (i : σ) :
    relativeCotangentSpaceMap (RingHom.id A) q.toRingHom q.commutes
        (toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩) =
      toRelativeCotangentSpace A B ⟨q (X i), map_X_mem_maximalIdeal_of_surjective hq i⟩ := by
  rw [relativeCotangentSpaceMap_toRelativeCotangentSpace]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- For a minimal relative presentation `q : A⟦X⟧ → B`, in any number of variables, the classes of
the images `q (X i)` of the variables in the relative cotangent space of `B` are linearly
independent. -/
theorem IsMinimalPresentation.linearIndependent (h : q.IsMinimalPresentation) :
    LinearIndependent (ResidueField B) fun i ↦
      toRelativeCotangentSpace A B
        ⟨q (X i), map_X_mem_maximalIdeal_of_surjective h.surjective i⟩ := by
  have := IsLocalHom.of_surjective q.toRingHom h.surjective
  set L := relativeCotangentSpaceMap (RingHom.id A) q.toRingHom q.commutes
  have hL : Function.Injective L :=
    ((isMinimalPresentation_iff_bijective_relativeCotangentSpaceMap h.surjective).mp h).1
  have hres : Function.Surjective (ResidueField.map q.toRingHom) := by
    intro y
    obtain ⟨b, rfl⟩ := residue_surjective y
    obtain ⟨s, rfl⟩ := h.surjective b
    exact ⟨residue _ s, ResidueField.map_residue _ s⟩
  -- `L` is injective, and carries the independent classes of the variables to those of `q (X i)`.
  convert TauCeti.linearIndependent_toRelativeCotangentSpace_X.map_of_surjective_injectiveₛ _
    L.toAddMonoidHom hres hL fun r m ↦ L.map_smulₛₗ r m using 1
  ext i
  exact (relativeCotangentSpaceMap_toRelativeCotangentSpace_X h.surjective i).symm

/-- **Minimality and linear independence.** A surjection `q : A⟦X⟧ → B` in finitely many
variables is a minimal relative presentation exactly when the classes of the images `q (X i)` of
the variables in the relative cotangent space of `B` are linearly independent, hence a basis. -/
theorem isMinimalPresentation_iff_linearIndependent [_root_.Finite σ]
    (hq : Function.Surjective q) :
    q.IsMinimalPresentation ↔ LinearIndependent (ResidueField B) fun i ↦
      toRelativeCotangentSpace A B ⟨q (X i), map_X_mem_maximalIdeal_of_surjective hq i⟩ := by
  refine ⟨IsMinimalPresentation.linearIndependent, fun hli ↦ ?_⟩
  classical
  have := Fintype.ofFinite σ
  have := IsLocalHom.of_surjective q.toRingHom hq
  set L := relativeCotangentSpaceMap (RingHom.id A) q.toRingHom q.commutes
  set v := TauCeti.relativeCotangentSpaceMvPowerSeriesBasis (σ := σ) (A := A)
  refine (isMinimalPresentation_iff_bijective_relativeCotangentSpaceMap hq).mpr
    ⟨(injective_iff_map_eq_zero L).mpr fun w hw ↦ ?_,
      relativeCotangentSpaceMap_surjective _ q.commutes hq⟩
  -- Write `w` in the basis `v` of classes of variables: `L` carries `v i` to the class of
  -- `q (X i)`, so the images of the coefficients of `w` are the coefficients of `L w = 0`.
  rw [← v.sum_repr w, map_sum] at hw
  simp only [LinearMap.map_smulₛₗ, v, TauCeti.relativeCotangentSpaceMvPowerSeriesBasis_apply,
    L, relativeCotangentSpaceMap_toRelativeCotangentSpace_X hq] at hw
  have hc := Fintype.linearIndependent_iff.mp hli _ hw
  refine v.ext_elem fun i ↦ ?_
  rw [map_zero, zero_apply]
  exact (map_eq_zero_iff _ (ResidueField.map q.toRingHom).injective).mp (hc i)

/-- For a minimal relative presentation `q : A⟦X⟧ → B` in finitely many variables, the classes of
the images `q (X i)` of the variables form a basis of the relative cotangent space of `B`. -/
noncomputable def IsMinimalPresentation.relativeCotangentBasis [_root_.Finite σ]
    (h : q.IsMinimalPresentation) :
    Module.Basis σ (ResidueField B) (RelativeCotangentSpace A B) :=
  .mk ((isMinimalPresentation_iff_linearIndependent h.surjective).mp h)
    (span_range_toRelativeCotangentSpace_map_X h.surjective).ge

/-- The basis vector at `i` of a minimal relative presentation is the class of `q (X i)`. -/
@[simp]
theorem IsMinimalPresentation.relativeCotangentBasis_apply [_root_.Finite σ]
    (h : q.IsMinimalPresentation) (i : σ) :
    h.relativeCotangentBasis i = toRelativeCotangentSpace A B
      ⟨q (X i), map_X_mem_maximalIdeal_of_surjective h.surjective i⟩ :=
  Module.Basis.mk_apply _ _ i

/-- **The number of variables of a minimal presentation is invariant.** A minimal relative
presentation of `B` in finitely many variables has exactly as many variables as the dimension of
the relative cotangent space `𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`. The statement holds for any `σ`, but for
infinitely many variables it only records that `Nat.card` and `Module.finrank` both take the junk
value zero: the relative cotangent space then contains the independent classes of the `q (X i)`. -/
theorem IsMinimalPresentation.card_eq_finrank (h : q.IsMinimalPresentation) :
    Nat.card σ = Module.finrank (ResidueField B) (RelativeCotangentSpace A B) := by
  cases finite_or_infinite σ with
  | inl _ => exact (Module.finrank_eq_nat_card_basis h.relativeCotangentBasis).symm
  | inr _ => rw [Nat.card_eq_zero_of_infinite, h.linearIndependent.finrank_eq_zero_of_infinite]

/-- A surjection `A⟦X⟧ → B` in finitely many variables has at least as many variables as the
dimension of the relative cotangent space of `B`. -/
theorem finrank_relativeCotangentSpace_le_card [_root_.Finite σ] (hq : Function.Surjective q) :
    Module.finrank (ResidueField B) (RelativeCotangentSpace A B) ≤ Nat.card σ := by
  have := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card, ← finrank_top, ← span_range_toRelativeCotangentSpace_map_X hq]
  exact finrank_range_le_card _

/-- **Minimality as a variable count.** A surjection `A⟦X⟧ → B` in finitely many variables is a
minimal relative presentation exactly when its number of variables is the dimension of the
relative cotangent space of `B`. -/
theorem isMinimalPresentation_iff_card_eq_finrank [_root_.Finite σ] (hq : Function.Surjective q) :
    q.IsMinimalPresentation ↔
      Nat.card σ = Module.finrank (ResidueField B) (RelativeCotangentSpace A B) := by
  refine ⟨IsMinimalPresentation.card_eq_finrank, fun h ↦ ?_⟩
  have := Fintype.ofFinite σ
  rw [isMinimalPresentation_iff_linearIndependent hq]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (span_range_toRelativeCotangentSpace_map_X hq).ge (by rwa [← Nat.card_eq_fintype_card])

/-- A surjection from a power series ring in no variables, that is, from `A` itself, is a minimal
relative presentation. For instance the quotient map from a discrete valuation ring onto its
residue field is one, although its kernel is not contained in the square of the maximal ideal. -/
theorem IsMinimalPresentation.of_isEmpty [IsEmpty σ] (hq : Function.Surjective q) :
    q.IsMinimalPresentation := by
  have hle := finrank_relativeCotangentSpace_le_card hq
  rw [Nat.card_of_isEmpty, Nat.le_zero] at hle
  rw [isMinimalPresentation_iff_card_eq_finrank hq, Nat.card_of_isEmpty, hle]

end AlgHom

namespace MvPowerSeries

variable {σ A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
  [IsPrecomplete (maximalIdeal A) A] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]

/-- **Minimal relative presentations from lifts of a basis.** Let `A` be a local ring that is
precomplete for its maximal ideal, and `B` a complete Noetherian local `A`-algebra whose residue
field is reached by `A`. If `b_i ∈ 𝔪_B` lift the vectors of a basis of the relative cotangent space
`𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`, then there is a minimal relative presentation `A⟦X_i⟧ → B` sending each
variable `X i` to `b_i`. -/
theorem exists_isMinimalPresentation_of_basis
    (hres : ∀ y : B, ∃ a : A, y - algebraMap A B a ∈ maximalIdeal B)
    (v : Module.Basis σ (ResidueField B) (RelativeCotangentSpace A B)) (b : σ → maximalIdeal B)
    (hb : ∀ i, toRelativeCotangentSpace A B (b i) = v i) :
    ∃ q : MvPowerSeries σ A →ₐ[A] B, q.IsMinimalPresentation ∧ ∀ i, q (X i) = b i := by
  have : Finite σ := Module.Finite.finite_basis v
  have : IsLocalHom (algebraMap A B) := .of_forall_exists_sub_mem_maximalIdeal hres
  have hspan : Submodule.span (ResidueField B)
      (Set.range fun i ↦ toRelativeCotangentSpace A B (b i)) = ⊤ := by
    simp only [hb, v.span_eq]
  obtain ⟨f, hf, hfC, hfX⟩ := exists_surjective_ringHom_of_maximalIdeal_le_sup
    (map_maximalIdeal_le (algebraMap A B)) hres (fun i ↦ (b i).property)
    ((span_range_toRelativeCotangentSpace_eq_top_iff A B b).mp hspan)
  let q : MvPowerSeries σ A →ₐ[A] B := { f with commutes' := DFunLike.congr_fun hfC }
  refine ⟨q, (AlgHom.isMinimalPresentation_iff_linearIndependent (q := q) hf).mpr ?_, hfX⟩
  convert v.linearIndependent using 1
  ext i
  rw [← hb i]
  congr 1
  exact Subtype.ext (hfX i)

/-- **Existence of minimal relative presentations.** Let `A` be a local ring that is precomplete
for its maximal ideal, and `B` a complete Noetherian local `A`-algebra whose residue field is
reached by `A`. Then `B` has a minimal relative presentation `A⟦X_1, …, X_d⟧ → B`, where `d` is the
dimension of the relative cotangent space `𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`. -/
theorem exists_isMinimalPresentation
    (hres : ∀ y : B, ∃ a : A, y - algebraMap A B a ∈ maximalIdeal B) :
    ∃ q : MvPowerSeries (Fin (Module.finrank (ResidueField B) (RelativeCotangentSpace A B))) A
      →ₐ[A] B, q.IsMinimalPresentation := by
  let v := Module.finBasis (ResidueField B) (RelativeCotangentSpace A B)
  choose b hb using fun i ↦ toRelativeCotangentSpace_surjective A B (v i)
  obtain ⟨q, hq, -⟩ := exists_isMinimalPresentation_of_basis hres v b hb
  exact ⟨q, hq⟩

end MvPowerSeries
