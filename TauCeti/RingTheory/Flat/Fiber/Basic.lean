/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.Flat.TensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Flat.Jacobson
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.Tower

/-!
# Fibrewise and closed-fibre criteria for flatness

Let `R → B` be a ring homomorphism and `M` a finitely presented `B`-module which is flat over
`R`. If for every prime `p` of `R` the base change of `M` to the fibre ring `B ⊗[R] κ(p)` is flat
over `B ⊗[R] κ(p)`, then `M` is flat over `B` (`Module.Flat.of_flat_fiber`). Geometrically: a
finite and finitely presented morphism `X ⟶ Y` of schemes over `S`, with `X` flat over `S`, is
flat as soon as its restriction to every fibre over `S` is flat. This deduces flatness of a finite
morphism between two families over `S` from flatness over fields, as is needed for
multiplication by an integer on an elliptic curve over an arbitrary base.

The local statement is `Module.Free.of_flat_fiber`: if `B` is local and `p` is the inverse image
of its maximal ideal in `R`, flatness of `M` over `R` and of its fibre `(B ⊗[R] κ(p)) ⊗[B] M` over
`B ⊗[R] κ(p)` make `M` free over `B`. Choose a presentation `0 → K → Bⁿ → M → 0`. As `M` is flat
over `R`, the sequence stays exact after `κ(p) ⊗[R] -`, which is base change along
`B → B ⊗[R] κ(p)`; as the fibre of `M` is flat, it stays exact after a further base change to
the residue field of `B`. So `κ(B) ⊗[B] K → κ(B)ⁿ` is injective, and Mathlib's
`Module.free_of_lTensor_residueField_injective` shows that `M` is free. No Noetherian hypothesis
is needed: finite presentation makes `K` finitely generated, which is what Nakayama's lemma
uses.

The global statement localizes at the maximal ideals `q` of `B`. The localization `B_q ⊗[B] M`
is still flat over `R` (`Module.Flat.tensorProduct_of_flat`), and its fibre over the prime of `R`
below `q` is a base change of the fibre of `M`.

For a local map `R → B`, there is also a criterion that tests only the closed fibre. It
applies to nonzero finite modules over a `B`-algebra `C` when `B` and `C` are Noetherian
and the maximal ideal of `B` maps into the Jacobson radical of `C`.

## Main results

* `Module.Free.of_flat_fiber`: the criterion over a local ring, with freeness as conclusion.
* `Module.Free.of_flat_of_map_maximalIdeal_eq`: the case of a local homomorphism whose closed fibre
  is a field, where no condition on `M` along the fibre is left.
* `Module.Flat.of_flat_fiber`: the criterion over an arbitrary ring.
* `Module.Flat.flat_and_flat_fiber_iff_flat_base_and_flat`: under the closed-fibre
  hypotheses above, `M` is flat over `R` with flat closed fibre if and only if `B` is flat
  over `R` and `M` is flat over `B`.
* `TauCeti.isLocalHom_algebraMap_of_nontrivial_tensorProduct_residueField`: a nontrivial closed
  fibre forces the algebra map from a local ring to be local.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, troisième partie, Théorème 11.3.10,
  the *critère de platitude par fibres*.
* The Stacks Project, Lemma 10.99.15 (Tag 00MP), the Noetherian version.
-/

public section

open TensorProduct IsLocalRing

/-- A local ring maps locally to any algebra with nontrivial closed fibre. -/
theorem TauCeti.isLocalHom_algebraMap_of_nontrivial_tensorProduct_residueField {R B : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [IsLocalRing R]
    [Nontrivial (B ⊗[R] (maximalIdeal R).ResidueField)] :
    IsLocalHom (algebraMap R B) := by
  refine ⟨fun x hu ↦ of_not_not fun hx ↦ ?_⟩
  let k := (maximalIdeal R).ResidueField
  let C := B ⊗[R] k
  have hxzero : algebraMap R k x = 0 :=
    RingHom.mem_ker.mp (by rwa [Ideal.ker_algebraMap_residueField, mem_maximalIdeal])
  have hzero : algebraMap B C (algebraMap R B x) = 0 := by
    rw [← IsScalarTower.algebraMap_apply R B C]
    let ι : k →ₐ[R] C := Algebra.TensorProduct.includeRight
    rw [← ι.commutes x, hxzero, map_zero]
  exact (hu.map (algebraMap B C)).ne_zero hzero

namespace Module

variable {R B M : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]

/-- **The fibrewise criterion for flatness, local form.** Let `B` be a local `R`-algebra and `p`
the inverse image in `R` of the maximal ideal of `B`. A finitely presented `B`-module `M` which
is flat over `R`, and whose fibre `(B ⊗[R] κ(p)) ⊗[B] M` is flat over `B ⊗[R] κ(p)`, is free
over `B`. -/
theorem Free.of_flat_fiber [IsLocalRing B] [Module.FinitePresentation B M] [Flat R M]
    (h : Flat (B ⊗[R] ((maximalIdeal B).comap (algebraMap R B)).ResidueField)
      ((B ⊗[R] ((maximalIdeal B).comap (algebraMap R B)).ResidueField) ⊗[B] M)) :
    Free B M := by
  set p := (maximalIdeal B).comap (algebraMap R B)
  set k := p.ResidueField
  set F := B ⊗[R] k
  -- The residue field of `B` is an algebra over the fibre ring `F`.
  let φ : k →ₐ[R] ResidueField B :=
    Ideal.ResidueField.liftₐ p (Algebra.ofId R (ResidueField B))
      (fun r hr ↦ by
        simpa [IsScalarTower.algebraMap_apply R B (ResidueField B), p] using hr)
      (fun r hr ↦ by
        simpa [IsScalarTower.algebraMap_apply R B (ResidueField B), IsUnit.mem_submonoid_iff,
          residue_ne_zero_iff_isUnit, p] using hr)
  let ψ : F →ₐ[B] ResidueField B :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) φ fun _ _ ↦ .all _ _
  let : Algebra F (ResidueField B) := ψ.toAlgebra
  have : IsScalarTower B F (ResidueField B) :=
    .of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
  -- A presentation `0 → K → Bⁿ → M → 0`, with `K` finitely generated.
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' B M
  have : Module.Finite B (LinearMap.ker g) := .of_fg (Module.FinitePresentation.fg_ker g hg)
  have hex := LinearMap.exact_subtype_ker_map g
  refine free_of_lTensor_residueField_injective _ g hg hex ?_
  -- `F ⊗[B] K → F ⊗[B] Bⁿ` is injective, since `M` is flat over `R`.
  have h₁ : Function.Injective ((LinearMap.ker g).subtype.baseChange F) :=
    g.baseChange_ker_subtype_injective_of_surjective_of_flat hg k
  -- The fibre `F ⊗[B] M` is flat over `F`, so `κ(B) ⊗[F] (F ⊗[B] K) → κ(B) ⊗[F] (F ⊗[B] Bⁿ)` is
  -- injective too.
  have h₂ := LinearMap.lTensor_injective_of_exact_of_flat (g.baseChange F)
    (LinearMap.lTensor_surjective F hg) _ h₁ (lTensor_exact F hex hg) (ResidueField B)
  -- Through `κ(B) ⊗[F] (F ⊗[B] N) ≃ κ(B) ⊗[B] N`, this is `κ(B) ⊗[B] K → κ(B) ⊗[B] Bⁿ`.
  let e (N : Type _) [AddCommGroup N] [Module B N] :=
    AlgebraTensorModule.cancelBaseChange B F (ResidueField B) (ResidueField B) N
  have key := LinearMap.congr_fun (AlgebraTensorModule.lTensor_comp_cancelBaseChange B F
    (ResidueField B) (M := ResidueField B) (LinearMap.ker g).subtype)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    AlgebraTensorModule.coe_lTensor] at key
  intro x y hxy
  obtain ⟨x, rfl⟩ := (e _).surjective x
  obtain ⟨y, rfl⟩ := (e _).surjective y
  rw [key, key] at hxy
  rw [h₂ ((e _).injective hxy)]

/-- Let `R → B` be a homomorphism of local rings such that the maximal ideal of `B` is generated by
the image of that of `R`, that is, the closed fibre of `B` over `R` is a field. Then a finitely
presented `B`-module which is flat over `R` is free over `B`. Neither ring is assumed Noetherian,
and `B` need not be flat over `R`. -/
theorem Free.of_flat_of_map_maximalIdeal_eq [IsLocalRing R] [IsLocalRing B]
    [Module.FinitePresentation B M] [Flat R M]
    (h : (maximalIdeal R).map (algebraMap R B) = maximalIdeal B) : Free B M := by
  have hp : (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R :=
    ((local_hom_tfae (algebraMap R B)).out 3 5).1 h.le
  set p := (maximalIdeal B).comap (algebraMap R B)
  have : p.IsMaximal := hp ▸ maximalIdeal.isMaximal R
  -- The fibre ring is `B ⧸ m_R B`, which is a field.
  let e : (B ⧸ p.map (algebraMap R B)) ≃ₐ[B] B ⊗[R] p.ResidueField :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B p).trans
      (Algebra.TensorProduct.congr .refl (.ofBijective (IsScalarTower.toAlgHom R (R ⧸ p) _)
        (Ideal.bijective_algebraMap_quotient_residueField p)))
  have hF : IsField (B ⊗[R] p.ResidueField) :=
    e.symm.toMulEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
      (by rw [hp, h]; infer_instance))
  refine .of_flat_fiber (R := R) ?_
  let := hF.toField
  -- The ring structure of this field is that of the fibre ring.
  exact inferInstanceAs (Flat (B ⊗[R] p.ResidueField) ((B ⊗[R] p.ResidueField) ⊗[B] M))

/-- **The fibrewise criterion for flatness.** Let `M` be a finitely presented `B`-module which is
flat over `R`. If for every prime `p` of `R` the fibre `(B ⊗[R] κ(p)) ⊗[B] M` is flat over the
fibre ring `B ⊗[R] κ(p)`, then `M` is flat over `B`. -/
theorem Flat.of_flat_fiber [Module.FinitePresentation B M] [Flat R M]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      Flat (B ⊗[R] p.ResidueField) ((B ⊗[R] p.ResidueField) ⊗[B] M)) :
    Flat B M := by
  have (q : Ideal B) [q.IsMaximal] :
      IsLocalizedModule.AtPrime q (TensorProduct.mk B (Localization.AtPrime q) M 1) :=
    (isLocalizedModule_iff_isBaseChange q.primeCompl _ _).mpr (TensorProduct.isBaseChange B M _)
  refine flat_of_isLocalized_maximal (R := B) B M (fun q _ ↦ Localization.AtPrime q ⊗[B] M)
    (fun q _ ↦ TensorProduct.mk B (Localization.AtPrime q) M 1) fun q _ ↦ ?_
  set Bq := Localization.AtPrime q
  have : Flat R (Bq ⊗[B] M) := Flat.tensorProduct_of_flat Bq
  -- The fibre of `Bq ⊗[B] M` is the base change of the fibre of `M` along `F → F'`.
  set p := (maximalIdeal Bq).comap (algebraMap R Bq)
  let F := B ⊗[R] p.ResidueField
  let F' := Bq ⊗[R] p.ResidueField
  let ψ : F →ₐ[B] F' := Algebra.TensorProduct.map (IsScalarTower.toAlgHom B B Bq) (AlgHom.id R _)
  let : Algebra F F' := ψ.toAlgebra
  have : IsScalarTower B F F' := .of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
  have := h p
  have : Free Bq (Bq ⊗[B] M) := Free.of_flat_fiber (R := R) <| Flat.of_linearEquiv
    ((AlgebraTensorModule.cancelBaseChange B Bq F' F' M).trans
      (AlgebraTensorModule.cancelBaseChange B F F' F' M).symm)
  exact Flat.trans B Bq _

/-- For a local map `R → B`, let `M` be a nonzero finite module over a Noetherian
`B`-algebra `C`, with `B` Noetherian. If the maximal ideal of `B` maps into the
Jacobson radical of `C` (in particular if `B → C` is local between local rings),
then `M` is flat over `R` with flat closed fibre if and only if `B` is flat over `R`
and `M` is flat over `B` (cf. Stacks Project, Tag 00MP). -/
theorem Flat.flat_and_flat_fiber_iff_flat_base_and_flat {C : Type*} [CommRing C] [Algebra B C]
    [Module C M] [IsScalarTower B C M] [Module.Finite C M] [Nontrivial M]
    [IsLocalRing R] [IsLocalRing B] [IsLocalHom (algebraMap R B)]
    [IsNoetherianRing B] [IsNoetherianRing C]
    (hBC : (maximalIdeal B).map (algebraMap B C) ≤ Ring.jacobson C) :
    (Flat R M ∧ Flat (B ⧸ (maximalIdeal R).map (algebraMap R B))
      (M ⧸ (maximalIdeal R).map (algebraMap R B) • (⊤ : Submodule B M))) ↔
      (Flat R B ∧ Flat B M) := by
  constructor
  · rintro ⟨hRM, hF⟩
    have hJ : ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B C) ≤
        Ring.jacobson C :=
      (Ideal.map_mono (map_maximalIdeal_le (algebraMap R B))).trans hBC
    -- The flatness and fibre arguments from `rintro` supply the instances for the criterion.
    have hBM : Flat B M := Flat.of_flat_quotient_map (T := C) hJ
    have hFaithful : FaithfullyFlat B M :=
      FaithfullyFlat.of_flat_of_map_maximalIdeal_le_jacobson hBC
    exact ⟨@Flat.of_faithfullyFlat_of_flat R B M _ _ _ _ _ _ _ hFaithful hRM, hBM⟩
  · rintro ⟨hRB, hBM⟩
    exact ⟨Flat.trans R B M, Flat.quotient_smul_top _⟩

end Module
