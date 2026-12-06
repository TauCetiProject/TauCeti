/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Filter
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Scalar extension of period invariants and admissibility

For a representation `ρ : Representation R G V` over an `F`-algebra `R`, a free `R`-algebra `S`
(with no finiteness hypothesis, covering infinite coefficient-field extensions such as `E ⊆ ℚ̄_p`),
and a period ring `B` over `F` with `G`-invariant scalar subring `E`, any `R`-basis `bS` of `S`
identifies `B ⊗[F] (S ⊗[R] V)` with `ι →₀ (B ⊗[F] V)` compatibly with the diagonal period action.

Because finitely supported functions have finite support, membership in `periodInvariantsFilter`
for any filter `l` on `G` is checked coordinatewise, yielding an `E`-linear equivalence
`periodInvariantsFilterBaseChangeEquiv` between `D_{B,l}(S ⊗[R] V)` and `ι →₀ D_{B,l}(V)`.
Under this identification, `periodComparisonFilter` on `S ⊗[R] V` corresponds to
`Finsupp.mapRange.linearMap` of `periodComparisonFilter` on `V`. Consequently, for any nontrivial
free `R`-algebra `S`, injectivity, surjectivity, and bijectivity of `periodComparisonFilter` (for
arbitrary `l`) and of `periodComparison` (globally or over any family of subgroups) are preserved
and reflected by scalar extension from `R` to `S`.

## Main definitions

* `Representation.periodBaseChangeEquiv`: `B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V))` induced by
  an `R`-basis `bS : Module.Basis ι R S` (with `periodBaseChangeEquiv_tmul` and
  `periodBaseChangeEquiv_symm_single`).
* `Representation.periodInvariantsFilterBaseChangeEquiv`:
  `D_{B,l}(S ⊗[R] V) ≃ₗ[E] (ι →₀ D_{B,l}(V))` for any filter `l` on `G` (with
  `coe_periodInvariantsFilterBaseChangeEquiv_apply`).
* `Representation.periodInvariantsBaseChangeEquiv`:
  `D_B(S ⊗[R] V) ≃ₗ[E] (ι →₀ D_B(V))` for global period invariants (with
  `coe_periodInvariantsBaseChangeEquiv_apply`).
* `Representation.periodComparisonFilterBaseChangeDomainEquiv`:
  `B ⊗[E] D_{B,l}(S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[E] D_{B,l}(V)))` (with
  `periodComparisonFilterBaseChangeDomainEquiv_tmul`).

## Main results

* `Representation.periodBaseChangeEquiv_periodAction`,
  `Representation.mem_periodInvariantsFilter_baseChange_iff`: equivariance and coordinatewise
  characterization of `l`-invariant periods under scalar extension.
* `Representation.periodBaseChangeEquiv_periodComparisonFilter_apply`: compatibility of
  `periodComparisonFilter` with `periodBaseChangeEquiv` and `Finsupp.mapRange.linearMap`.
* `Representation.periodComparisonFilter_baseChange_injective_iff`,
  `Representation.periodComparisonFilter_baseChange_surjective_iff`,
  `Representation.periodComparisonFilter_baseChange_bijective_iff`: preservation and reflection
  of filter admissibility under free nontrivial scalar extension.
* `Representation.periodComparison_baseChange_injective_iff`,
  `Representation.periodComparison_baseChange_surjective_iff`,
  `Representation.periodComparison_baseChange_bijective_iff`,
  `Representation.exists_subgroup_periodComparison_baseChange_bijective_iff`: global and
  potential admissibility criteria under scalar extension.

## Provenance

Original formalization with no external formal source; formalizes the coefficient-extension
invariance of period invariants and admissibility in the `Representation.periodInvariantsFilter`
and `Representation.periodComparison` framework.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

section BasisEquiv

variable {F R S V ι : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
  [Semiring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommMonoid V] [Module R V] [Module F V] [IsScalarTower F R V]
  (B : Type*) [CommSemiring B] [Algebra F B]

/-- An `R`-basis `bS : Module.Basis ι R S` induces a `B`-linear coordinate equivalence
`B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V))`. -/
noncomputable def periodBaseChangeEquiv (bS : Module.Basis ι R S) :
    B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V)) := by
  classical
  let eV : S ⊗[R] V ≃ₗ[F] (ι →₀ V) :=
    ((TensorProduct.congr bS.repr (LinearEquiv.refl R V)).trans
      (TensorProduct.finsuppScalarLeft R V ι)).restrictScalars F
  exact (AlgebraTensorModule.congr (LinearEquiv.refl B B) eV).trans
    (TensorProduct.finsuppRight F B B V ι)

/-- Evaluation of `periodBaseChangeEquiv` on pure tensors. -/
@[simp]
theorem periodBaseChangeEquiv_tmul (bS : Module.Basis ι R S) (b : B) (s : S) (v : V) (i : ι) :
    periodBaseChangeEquiv B bS (b ⊗ₜ[F] (s ⊗ₜ[R] v)) i = b ⊗ₜ[F] (bS.repr s i • v) := by
  classical
  simp [periodBaseChangeEquiv, TensorProduct.finsuppRight_apply_tmul_apply,
    TensorProduct.finsuppScalarLeft_apply_tmul_apply]

/-- Action of `(periodBaseChangeEquiv B bS).symm` on a single-coordinate pure tensor. -/
@[simp]
theorem periodBaseChangeEquiv_symm_single (bS : Module.Basis ι R S) (i : ι) (b : B) (v : V) :
    (periodBaseChangeEquiv B bS).symm (Finsupp.single i (b ⊗ₜ[F] v)) =
      b ⊗ₜ[F] (bS i ⊗ₜ[R] v) := by
  classical
  simp [periodBaseChangeEquiv, TensorProduct.finsuppRight_symm_apply_single,
    TensorProduct.finsuppScalarLeft_symm_apply_single]

end BasisEquiv

section InvariantsAndComparison

variable {F R S G V ι : Type*} [Field F] [CommSemiring R] [Algebra F R]
  [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower F R V]
  [Monoid G] (B : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B]
  [SMulCommClass G F B]

/-- `periodBaseChangeEquiv` intertwines the diagonal period action on `S ⊗[R] V` with the
coordinatewise diagonal period action on `V`. -/
@[simp]
theorem periodBaseChangeEquiv_periodAction (bS : Module.Basis ι R S) (ρ : Representation R G V)
    (g : G) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS (((ρ.baseChange S).restrictScalars F).periodAction B g x) i =
      (ρ.restrictScalars F).periodAction B g (periodBaseChangeEquiv B bS x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | tmul s v => simp [periodAction_tmul, map_smul]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
        map_add, hw₁, hw₂]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, map_add, hx, hy]

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Membership in `periodInvariantsFilter B E l` for `S ⊗[R] V` is checked coordinatewise along
any `R`-basis of `S`. -/
theorem mem_periodInvariantsFilter_baseChange_iff (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) (x : B ⊗[F] (S ⊗[R] V)) :
    x ∈ ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ↔
      ∀ i, periodBaseChangeEquiv B bS x i ∈ (ρ.restrictScalars F).periodInvariantsFilter B E l := by
  simp only [mem_periodInvariantsFilter_iff]
  refine ⟨fun hx i ↦ hx.mono fun g hg ↦ ?_, fun hx ↦ ?_⟩
  · rw [← periodBaseChangeEquiv_periodAction, hg]
  · have hfin : ∀ᶠ g in l, ∀ i ∈ (periodBaseChangeEquiv B bS x).support,
        (ρ.restrictScalars F).periodAction B g (periodBaseChangeEquiv B bS x i) =
          periodBaseChangeEquiv B bS x i :=
      Filter.eventually_all_finset _ |>.mpr fun i _ ↦ hx i
    refine hfin.mono fun g hg ↦ (periodBaseChangeEquiv B bS).injective (Finsupp.ext fun i ↦ ?_)
    rw [periodBaseChangeEquiv_periodAction]
    by_cases hi : i ∈ (periodBaseChangeEquiv B bS x).support
    · exact hg i hi
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]

/-- `periodBaseChangeEquiv` restricts to an `E`-linear equivalence between `l`-invariant periods of
`S ⊗[R] V` and finitely supported families of `l`-invariant periods of `V`. -/
noncomputable def periodInvariantsFilterBaseChangeEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) :
    ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ≃ₗ[E]
      (ι →₀ (ρ.restrictScalars F).periodInvariantsFilter B E l) where
  toFun x :=
    { toFun := fun i ↦ ⟨periodBaseChangeEquiv B bS x.val i,
        (mem_periodInvariantsFilter_baseChange_iff B E bS ρ l x.val).mp x.prop i⟩
      support := (periodBaseChangeEquiv B bS x.val).support
      mem_support_toFun := fun i ↦ by simp [Subtype.ext_iff] }
  invFun y :=
    ⟨(periodBaseChangeEquiv B bS).symm (y.mapRange Subtype.val rfl),
      (mem_periodInvariantsFilter_baseChange_iff B E bS ρ l _).mpr fun i ↦ by
        simp⟩
  map_add' x y := by ext i; simp
  map_smul' e x := by
    ext i
    simp only [SetLike.val_smul, ← algebraMap_smul B e, LinearEquiv.map_smul,
      Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply, Finsupp.coe_mk]
  left_inv x := Subtype.ext <| (periodBaseChangeEquiv B bS).injective <| by ext i; simp
  right_inv y := by ext i; simp

/-- Evaluation of `periodInvariantsFilterBaseChangeEquiv` at coordinate `i`. -/
@[simp]
theorem coe_periodInvariantsFilterBaseChangeEquiv_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) (i : ι) :
    (periodInvariantsFilterBaseChangeEquiv B E bS ρ l x i : B ⊗[F] V) =
      periodBaseChangeEquiv B bS x.val i := by
  rfl

/-- `periodBaseChangeEquiv` restricts to an `E`-linear equivalence between global period invariants
of `S ⊗[R] V` and finitely supported families of global period invariants of `V`. -/
noncomputable def periodInvariantsBaseChangeEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) :
    ((ρ.baseChange S).restrictScalars F).periodInvariants B E ≃ₗ[E]
      (ι →₀ (ρ.restrictScalars F).periodInvariants B E) :=
  (LinearEquiv.ofEq _ _ (periodInvariantsFilter_top _).symm).trans
    ((periodInvariantsFilterBaseChangeEquiv B E bS ρ ⊤).trans
      (Finsupp.mapRange.linearEquiv (LinearEquiv.ofEq _ _ (periodInvariantsFilter_top _))))

/-- Evaluation of `periodInvariantsBaseChangeEquiv` at coordinate `i`. -/
@[simp]
theorem coe_periodInvariantsBaseChangeEquiv_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι) :
    (periodInvariantsBaseChangeEquiv B E bS ρ x i : B ⊗[F] V) =
      periodBaseChangeEquiv B bS x.val i := by
  simp [periodInvariantsBaseChangeEquiv]

/-- The `B`-linear equivalence on the domain of `periodComparisonFilter` induced by an `R`-basis
of `S`. -/
noncomputable def periodComparisonFilterBaseChangeDomainEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) :
    B ⊗[E] ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ≃ₗ[B]
      (ι →₀ (B ⊗[E] (ρ.restrictScalars F).periodInvariantsFilter B E l)) := by
  classical
  exact (AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (periodInvariantsFilterBaseChangeEquiv B E bS ρ l)).trans
    (TensorProduct.finsuppRight E B B _ ι)

/-- Evaluation of `periodComparisonFilterBaseChangeDomainEquiv` on pure tensors. -/
@[simp]
theorem periodComparisonFilterBaseChangeDomainEquiv_tmul (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) (b : B)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) (i : ι) :
    periodComparisonFilterBaseChangeDomainEquiv B E bS ρ l (b ⊗ₜ[E] x) i =
      b ⊗ₜ[E] periodInvariantsFilterBaseChangeEquiv B E bS ρ l x i := by
  classical
  simp [periodComparisonFilterBaseChangeDomainEquiv, TensorProduct.finsuppRight_apply_tmul_apply]

/-- `periodComparisonFilter` on `S ⊗[R] V` corresponds under `periodBaseChangeEquiv` to the
coordinatewise `periodComparisonFilter` on `V`. -/
theorem periodBaseChangeEquiv_periodComparisonFilter_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G)
    (a : B ⊗[E] ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l a) =
      Finsupp.mapRange.linearMap ((ρ.restrictScalars F).periodComparisonFilter B E l)
        (periodComparisonFilterBaseChangeDomainEquiv B E bS ρ l a) := by
  induction a using TensorProduct.inductionOn with
  | tmul b x =>
    ext i
    simp [periodComparisonFilter_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end InvariantsAndComparison

section Admissibility

variable {F R S G V : Type*} [Field F] [CommSemiring R] [Algebra F R]
  [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [Module.Free R S] [Nontrivial S]
  [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower F R V]
  [Monoid G] (B E : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B]
  [SMulCommClass G F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- For a nontrivial free `R`-algebra `S`, injectivity of `periodComparisonFilter B E l` is
preserved and reflected by scalar extension from `R` to `S`. -/
theorem periodComparisonFilter_baseChange_injective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Injective ((ρ.restrictScalars F).periodComparisonFilter B E l) := by
  let bS := Module.Free.chooseBasis R S
  let eD := periodComparisonFilterBaseChangeDomainEquiv (F := F) B E bS ρ l
  have hcomp : Function.Injective
      (Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
        ((ρ.restrictScalars F).periodComparisonFilter B E l)) ↔
      Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) := by
    have hfun : ⇑(periodBaseChangeEquiv B bS) ∘
        ⇑(((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) =
        ⇑(Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
          ((ρ.restrictScalars F).periodComparisonFilter B E l)) ∘ ⇑eD :=
      funext (periodBaseChangeEquiv_periodComparisonFilter_apply B E bS ρ l)
    rw [← (periodBaseChangeEquiv B bS).injective.of_comp_iff, hfun]
    exact ⟨fun h ↦ h.comp eD.injective, fun h x y hxy ↦ by
      simpa using congrArg eD (h (by simpa using hxy :
        Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
          ((ρ.restrictScalars F).periodComparisonFilter B E l) (eD (eD.symm x)) =
        Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
          ((ρ.restrictScalars F).periodComparisonFilter B E l) (eD (eD.symm y))))⟩
  rw [← hcomp]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Finsupp.mapRange_injective _ (map_zero _) h⟩
  obtain ⟨i⟩ := bS.index_nonempty
  exact Finsupp.single_injective i (h (by simp [Finsupp.mapRange_single, hxy] :
    Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
        ((ρ.restrictScalars F).periodComparisonFilter B E l)
        (Finsupp.single i x) =
      Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
        ((ρ.restrictScalars F).periodComparisonFilter B E l)
        (Finsupp.single i y)))

/-- For a nontrivial free `R`-algebra `S`, surjectivity of `periodComparisonFilter B E l` is
preserved and reflected by scalar extension from `R` to `S`. -/
theorem periodComparisonFilter_baseChange_surjective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Surjective ((ρ.restrictScalars F).periodComparisonFilter B E l) := by
  let bS := Module.Free.chooseBasis R S
  let eD := periodComparisonFilterBaseChangeDomainEquiv (F := F) B E bS ρ l
  have hcomp : Function.Surjective
      (Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
        ((ρ.restrictScalars F).periodComparisonFilter B E l)) ↔
      Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) := by
    have hfun : ⇑(periodBaseChangeEquiv B bS) ∘
        ⇑(((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) =
        ⇑(Finsupp.mapRange.linearMap (α := Module.Free.ChooseBasisIndex R S)
          ((ρ.restrictScalars F).periodComparisonFilter B E l)) ∘ ⇑eD :=
      funext (periodBaseChangeEquiv_periodComparisonFilter_apply B E bS ρ l)
    have hsurj : Function.Surjective (⇑(periodBaseChangeEquiv B bS) ∘
        ⇑(((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l)) ↔
        Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) :=
      ⟨fun h y ↦ let ⟨x, hx⟩ := h (periodBaseChangeEquiv B bS y)
        ⟨x, (periodBaseChangeEquiv B bS).injective hx⟩,
       fun h ↦ (periodBaseChangeEquiv B bS).surjective.comp h⟩
    rw [← hsurj, hfun]
    exact ⟨fun h ↦ h.comp eD.surjective, fun h y ↦ let ⟨x, hx⟩ := h y; ⟨eD x, hx⟩⟩
  rw [← hcomp]
  refine ⟨fun h y ↦ ?_, fun h ↦ Finsupp.mapRange_surjective _ (map_zero _) h⟩
  obtain ⟨i⟩ := bS.index_nonempty
  obtain ⟨x, hx⟩ := h (Finsupp.single i y)
  exact ⟨x i, by simpa using congrArg (fun f ↦ f i) hx⟩

/-- For a nontrivial free `R`-algebra `S`, bijectivity of `periodComparisonFilter B E l` is
preserved and reflected by scalar extension from `R` to `S`. -/
theorem periodComparisonFilter_baseChange_bijective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Bijective ((ρ.restrictScalars F).periodComparisonFilter B E l) :=
  and_congr (periodComparisonFilter_baseChange_injective_iff B E ρ l)
    (periodComparisonFilter_baseChange_surjective_iff B E ρ l)

/-- For a nontrivial free `R`-algebra `S`, injectivity of `periodComparison B E` is preserved and
reflected by scalar extension from `R` to `S`. -/
theorem periodComparison_baseChange_injective_iff (ρ : Representation R G V) :
    Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Injective ((ρ.restrictScalars F).periodComparison B E) := by
  let e₁ := AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (LinearEquiv.ofEq _ _
      (periodInvariantsFilter_top (B := B) (E := E) ((ρ.baseChange S).restrictScalars F)))
  let e₂ := AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (LinearEquiv.ofEq _ _
      (periodInvariantsFilter_top (B := B) (E := E) (ρ.restrictScalars F)))
  have h₁ : ∀ a, ((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E ⊤ a =
      ((ρ.baseChange S).restrictScalars F).periodComparison B E (e₁ a) := fun a ↦ by
    induction a using TensorProduct.inductionOn with
    | tmul b x => simp [e₁, periodComparisonFilter_tmul, periodComparison_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have h₂ : ∀ a, (ρ.restrictScalars F).periodComparisonFilter B E ⊤ a =
      (ρ.restrictScalars F).periodComparison B E (e₂ a) := fun a ↦ by
    induction a using TensorProduct.inductionOn with
    | tmul b x => simp [e₂, periodComparisonFilter_tmul, periodComparison_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hi₁ : Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E ⊤) :=
    ⟨fun h x y hxy ↦ e₁.injective (h (by rw [← h₁, ← h₁, hxy])), fun h x y hxy ↦ by
      simpa using congrArg e₁
        (h (a₁ := e₁.symm x) (a₂ := e₁.symm y) (by rw [h₁, h₁]; simpa using hxy))⟩
  have hi₂ : Function.Injective ((ρ.restrictScalars F).periodComparison B E) ↔
      Function.Injective ((ρ.restrictScalars F).periodComparisonFilter B E ⊤) :=
    ⟨fun h x y hxy ↦ e₂.injective (h (by rw [← h₂, ← h₂, hxy])), fun h x y hxy ↦ by
      simpa using congrArg e₂
        (h (a₁ := e₂.symm x) (a₂ := e₂.symm y) (by rw [h₂, h₂]; simpa using hxy))⟩
  rw [hi₁, hi₂]
  exact periodComparisonFilter_baseChange_injective_iff B E ρ ⊤

/-- For a nontrivial free `R`-algebra `S`, surjectivity of `periodComparison B E` is preserved and
reflected by scalar extension from `R` to `S`. -/
theorem periodComparison_baseChange_surjective_iff (ρ : Representation R G V) :
    Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Surjective ((ρ.restrictScalars F).periodComparison B E) := by
  rw [← periodComparisonFilter_surjective_top_iff, ← periodComparisonFilter_surjective_top_iff,
    periodComparisonFilter_baseChange_surjective_iff]

/-- For a nontrivial free `R`-algebra `S`, bijectivity of `periodComparison B E` is preserved and
reflected by scalar extension from `R` to `S`. -/
theorem periodComparison_baseChange_bijective_iff (ρ : Representation R G V) :
    Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Bijective ((ρ.restrictScalars F).periodComparison B E) :=
  and_congr (periodComparison_baseChange_injective_iff B E ρ)
    (periodComparison_baseChange_surjective_iff B E ρ)

/-- Potential admissibility (admissibility after restriction to some subgroup in a family `P`) is
preserved and reflected by nontrivial free scalar extension. -/
theorem exists_subgroup_periodComparison_baseChange_bijective_iff {G : Type*} [Group G]
    [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]
    (ρ : Representation R G V) (P : Subgroup G → Prop) :
    (∃ H : Subgroup G, P H ∧ Function.Bijective
        (periodComparison B (((ρ.baseChange S).restrictScalars F).comp H.subtype) E)) ↔
      (∃ H : Subgroup G, P H ∧ Function.Bijective
        (periodComparison B ((ρ.restrictScalars F).comp H.subtype) E)) := by
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  let ρH : Representation R H V := ρ.comp H.subtype
  have h1 : ((ρ.baseChange S).restrictScalars F).comp H.subtype =
      (ρH.baseChange S).restrictScalars F := by
    ext g x; simp [ρH]
  have h2 : (ρ.restrictScalars F).comp H.subtype = ρH.restrictScalars F := by
    ext g x; simp [ρH]
  rw [h1, h2]
  exact periodComparison_baseChange_bijective_iff B E ρH

end Admissibility

end Representation
