/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.AdicCompletion.Pi
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.Quotient.Radical
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

/-!
# Adic completion of finite modules

Over an `I`-adically complete Noetherian ring, every finitely generated module is `I`-adically
complete. Precompleteness passes along surjective linear maps, because the adic completion functor
preserves surjections; a finite module is a quotient of a finite free module, which is complete by
`IsAdicComplete.pi`. Dually, adic separatedness passes along injective linear maps, hence to
submodules and to arbitrary free modules over an `I`-adically separated ring. Over a Noetherian
ring, Hausdorffness of all finite modules is the Krull intersection theorem
(`IsHausdorff.of_le_jacobson`), available because `I` lies in the Jacobson radical of a complete
ring.

This is what makes a finite algebra over a complete Noetherian ring Henselian along the extended
ideal, the input for lifting idempotents in such an algebra.

Over any commutative ring, the completion of a finite module is generated over the completed ring
by the image of the module, so linear maps over the completed ring out of it are determined by
their restrictions to the module.

## Main results

* `IsHausdorff.of_injective`: adic Hausdorffness passes along an injective linear map, hence to
  every submodule (`Submodule.isHausdorff`) and to every free module (`IsHausdorff.of_free`).
* `IsHausdorff.of_finite_of_isTorsionFree`: over an adically separated domain, every finite
  torsion-free module is adically separated, by embedding it into a finite free module.
  The principal-ideal case for finite domain extensions is used in the proof of Habiro’s
  Theorem 5.2.
* `IsPrecomplete.of_surjective`: adic precompleteness passes along a surjective linear map.
* `IsAdicComplete.of_retract`: a linear retract of an adically complete module is complete.
* `IsPrecomplete.of_finite`: a finite module over an adically precomplete ring is precomplete.
* `IsPrecomplete.tensorProduct_of_finite`: more generally, `V ⊗[R] M` is precomplete for a
  precomplete module `V` and a finite module `M`.
* `Module.Finite.of_finite_quotient_smul_top`: Nakayama's lemma for complete rings, an adically
  separated module over an adically precomplete ring is finite once its reduction is.
* `LinearMap.le_range_of_le_range_sup_smul`: a submodule `N` with `N ≤ range f + J N` lies in the
  range of `f`, given precompleteness of the source and separatedness of the target.
* `Submodule.le_of_le_sup_smul_of_fg`: Nakayama's lemma for a submodule `N'` with
  `N' ≤ N ⊔ I • N'` of a separated module over a precomplete ring, where `N` rather than `N'` is
  finitely generated.
* `Module.Finite.of_finite_quotient_smul_top_of_map_le_jacobson` and
  `Module.Finite.of_finite_quotient_maximalIdeal_smul_top`: finiteness from a residual fibre. A
  finite module over a Noetherian algebra `S` in whose Jacobson radical `I S` lies, for instance a
  Noetherian local algebra over a local ring `R` along a local map, is finite over the
  precomplete ring `R` once its reduction modulo `I` is. The algebra `S` need not be complete.
* `Module.Finite.of_radical_map_maximalIdeal_eq`: a Noetherian local algebra over a precomplete
  local ring is finite if its residue field is and the extended maximal ideal is primary to its
  maximal ideal.
* `IsAdicComplete.of_finite`: a finite module over an adically complete Noetherian ring is
  complete.
* `IsAdicComplete.of_finite_projective`: a finite projective module over an adically complete
  ring is complete, without a Noetherian hypothesis.
* `IsAdicComplete.tensorProduct_left_of_finite_projective`: the tensor product of a finite
  projective module with an adically complete module is complete, over any ring.
* `IsAdicComplete.tensorProduct_of_finite_projective` and
  `IsAdicComplete.tensorProduct_right_of_finite_projective`: base-changing an `I`-adically complete
  `A`-algebra `S` by a finite projective `A`-algebra `T` yields an adically complete ring (both for
  the extended ideal in `S ⊗[A] T` and for a matching ideal `J` of `T` via `rightAlgebra`).
* `IsPrecomplete.of_finite_of_isLocalRing`: a finite local algebra over a precomplete local ring
  is precomplete at its own maximal ideal, without a Noetherian hypothesis.
* `IsAdicComplete.of_finite_of_isLocalRing`: a finite local algebra over a complete Noetherian
  local ring is complete at its own maximal ideal.
* `TauCeti.IsAdicComplete.of_finite_of_isLocalRing_of_fg`: over a complete local ring it suffices
  that the maximal ideal is finitely generated, since the ring is then Noetherian.
* `AdicCompletion.ofTensorProduct_bijective_of_finite_projective`: completion of a finite
  projective module agrees with scalar extension to the completed ring.
* `AdicCompletion.linearMap_ext_of_finite`: a linear map over the completion out of the completion
  of a finite module is determined on the image of the module, since
  `AdicCompletion.ofTensorProduct` is surjective.
* `AdicCompletion.finite`: the `I`-adic completion of a finite `R`-module is a finite module over
  `AdicCompletion I R`.
* `AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherianRing`: `R̂ ⊗[R] M → M̂` is
  bijective for a finite module `M` over a Noetherian ring `R`, with `R` and `M` in arbitrary
  universes.

## References

* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci.
  **40** (2004), 1127–1146, proof of Theorem 5.2.
-/

public section

open AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Adic separatedness passes along an injective linear map. -/
theorem IsHausdorff.of_injective [IsHausdorff I N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    IsHausdorff I M :=
  AdicCompletion.of_injective_iff.mp fun _ _ hxy ↦ hf <| AdicCompletion.of_injective I N <| by
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hxy]

/-- Every submodule of an `I`-adically separated module is `I`-adically separated. -/
instance Submodule.isHausdorff [IsHausdorff I M] (P : Submodule R M) : IsHausdorff I P :=
  .of_injective I P.subtype P.injective_subtype

/-- Adic precompleteness passes along a surjective linear map: the adic completion functor
preserves surjections. -/
theorem IsPrecomplete.of_surjective [IsPrecomplete I M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.mp fun y ↦ ?_
  obtain ⟨z, rfl⟩ := map_surjective I hf y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective I M z
  exact ⟨f x, (map_of I f x).symm⟩

/-- A linear retract of an `I`-adically complete module is `I`-adically complete. -/
theorem IsAdicComplete.of_retract [IsAdicComplete I M] (i : N →ₗ[R] M) (s : M →ₗ[R] N)
    (h : s ∘ₗ i = LinearMap.id) : IsAdicComplete I N where
  toIsHausdorff := .of_injective I i (LinearMap.injective_of_comp_eq_id i s h)
  toIsPrecomplete := .of_surjective I s (LinearMap.surjective_of_comp_eq_id i s h)

variable (M)

/-- Every free module over an `I`-adically separated ring is `I`-adically separated. -/
theorem IsHausdorff.of_free [IsHausdorff I R] [Module.Free R M] : IsHausdorff I M :=
  .of_injective I
    (LinearMap.pi fun i ↦
      FunLike.evalLinearMap _ _ i ∘ₗ (Module.Free.chooseBasis R M).repr.toLinearMap)
    fun _ _ h ↦ (Module.Free.chooseBasis R M).repr.injective (Finsupp.ext fun i ↦ congrFun h i)

/-- Over an `I`-adically separated domain, every finite torsion-free module is
`I`-adically separated, without a Noetherian hypothesis. -/
theorem IsHausdorff.of_finite_of_isTorsionFree {I : Ideal R} [IsDomain R]
    [Module.Finite R M] [Module.IsTorsionFree R M] (h : IsHausdorff I R) : IsHausdorff I M := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree R M
  exact IsHausdorff.of_injective I f hf

/-- A finite module over an `I`-adically precomplete ring is `I`-adically precomplete. -/
theorem IsPrecomplete.of_finite [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact IsPrecomplete.of_surjective I f hf

variable {M} in
open scoped TensorProduct in
/-- The tensor product of an `I`-adically precomplete module with a finite module is
`I`-adically precomplete. Neither flatness nor a Noetherian hypothesis is needed; `V = R` is
`IsPrecomplete.of_finite`. -/
theorem IsPrecomplete.tensorProduct_of_finite {V : Type*} [AddCommGroup V] [Module R V]
    [IsPrecomplete I V] [Module.Finite R M] : IsPrecomplete I (V ⊗[R] M) := by
  -- `V ⊗ M` is a quotient of `V ⊗ Rⁿ`, a finite power of `V`.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : IsPrecomplete I (V ⊗[R] (Fin n → R)) := .of_surjective I
    (TensorProduct.piScalarRight R R V (Fin n)).symm.toLinearMap
    (TensorProduct.piScalarRight R R V _).symm.surjective
  exact .of_surjective I (f.lTensor V) (LinearMap.lTensor_surjective V hf)

/-- **Nakayama's lemma for adically complete rings**: an `I`-adically separated module over an
`I`-adically precomplete ring is finite as soon as its reduction modulo `I` is. Lifting finitely
many generators of `M ⧸ I • M` gives a map from a finite free module which is surjective modulo
`I`, hence surjective (`surjective_of_mkQ_comp_surjective`). No Noetherian hypothesis is needed. -/
theorem Module.Finite.of_finite_quotient_smul_top [IsPrecomplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))] : Module.Finite R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (M ⧸ (I • ⊤ : Submodule R M))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (I • ⊤ : Submodule R M).mkQ f
    (Submodule.mkQ_surjective _)
  have : IsPrecomplete I (Fin n → R) := .of_finite I _
  exact .of_surjective g (surjective_of_mkQ_comp_surjective (I := I) (hg ▸ hf))

/-- **Successive approximation for submodules.** Let `f : A → B` be linear with `A` `J`-adically
precomplete and `B` `J`-adically separated. A submodule `N` of `B` contained in `range f + J N` is
contained in the range of `f`. -/
theorem LinearMap.le_range_of_le_range_sup_smul {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (J : Ideal R) [IsPrecomplete J A]
    [IsHausdorff J B] {N : Submodule R B} (h : N ≤ LinearMap.range f ⊔ J • N) :
    N ≤ LinearMap.range f := by
  let P := LinearMap.range f ⊔ N
  let f' : A →ₗ[R] P :=
    f.codRestrict P fun x ↦ Submodule.mem_sup_left (LinearMap.mem_range_self f x)
  have hmap : (J • ⊤ ⊔ LinearMap.range f').map P.subtype = J • P ⊔ LinearMap.range f := by
    simp only [f', Submodule.map_sup, Submodule.map_smul'', Submodule.map_subtype_top,
      ← LinearMap.range_comp, LinearMap.subtype_comp_codRestrict]
  have hP : P ≤ J • P ⊔ LinearMap.range f :=
    sup_le le_sup_right <| h.trans <| sup_le le_sup_right <|
      le_sup_of_le_left <| Submodule.smul_mono le_rfl le_sup_right
  have hf' : Function.Surjective f' := by
    refine surjective_of_mkQ_comp_surjective (I := J) ?_
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, eq_top_iff,
      ← Submodule.map_le_map_iff_of_injective P.injective_subtype, hmap, Submodule.map_subtype_top]
    exact hP
  intro y hy
  obtain ⟨a, ha⟩ := hf' ⟨y, Submodule.mem_sup_right hy⟩
  exact ⟨a, (LinearMap.codRestrict_apply P f a).symm.trans (congrArg Subtype.val ha)⟩

/-- **Nakayama's lemma for submodules over a precomplete ring.** Let `M` be an `I`-adically
separated module over an `I`-adically precomplete ring, and let `N` be a finitely generated
submodule. If `N' ≤ N ⊔ I • N'`, then `N' ≤ N`. The submodule `N'` need not be finitely generated,
unlike in Mathlib's `Submodule.le_of_le_smul_of_le_jacobson`. -/
theorem Submodule.le_of_le_sup_smul_of_fg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} [IsPrecomplete I R] [IsHausdorff I M] {N N' : Submodule R M} (hN : N.FG)
    (h : N' ≤ N ⊔ I • N') : N' ≤ N := by
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  have : IsPrecomplete I N := .of_finite I N
  simpa using N.subtype.le_range_of_le_range_sup_smul I (by simpa using h)

/-- **Finiteness from a residual fibre.** Let `S` be a Noetherian `R`-algebra such that `I S` lies
in the Jacobson radical of `S`. A finite `S`-module `M` is finite over the `I`-adically precomplete
ring `R` once `M ⧸ I • M` is. No completeness of `S` is needed. -/
theorem Module.Finite.of_finite_quotient_smul_top_of_map_le_jacobson [IsPrecomplete I R]
    {S : Type*} [CommRing S] [IsNoetherianRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M] (hI : I.map (algebraMap R S) ≤ Ring.jacobson S)
    [Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))] : Module.Finite R M :=
  have := IsHausdorff.map_algebraMap_iff.mp (IsHausdorff.of_le_jacobson _ M hI)
  .of_finite_quotient_smul_top I M

/-- **Finiteness from a residual fibre**, local form. Let `S` be a Noetherian local algebra over a
local ring `R` along a local map, with `R` precomplete for its maximal ideal `𝔪`. A finite
`S`-module `M`, for instance `S` itself, is finite over `R` once `M ⧸ 𝔪 M` is. Neither
completeness of `S` nor injectivity of `R → S` is needed. -/
theorem Module.Finite.of_finite_quotient_maximalIdeal_smul_top [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M]
    [Module.Finite R (M ⧸ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R M))] :
    Module.Finite R M :=
  .of_finite_quotient_smul_top_of_map_le_jacobson (IsLocalRing.maximalIdeal R) M <|
    (Ideal.map_le_iff_le_comap.mpr fun _ ↦ map_nonunit _ _).trans
      (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge

/-- **Finiteness over a complete local ring from a primary extended maximal ideal.** Let `S` be a
Noetherian local algebra over a local ring `R` which is precomplete for its maximal ideal `𝔪`. If
the residue field of `S` is finite over `R` and the radical of `𝔪 S` is the maximal ideal of `S`,
then `S` is finite over `R`. -/
theorem Module.Finite.of_radical_map_maximalIdeal_eq (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [Module.Finite R (IsLocalRing.ResidueField S)]
    (h : ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).radical =
      IsLocalRing.maximalIdeal S) : Module.Finite R S := by
  let J := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  have : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_tfae _).out 3 1).mp (Ideal.le_radical.trans h.le)
  have : Module.Finite R (S ⧸ J.radical) := by
    rw [h]
    exact inferInstanceAs (Module.Finite R (IsLocalRing.ResidueField S))
  have hJ : Module.Finite R (S ⧸ J) :=
    J.moduleFinite_quotient_of_radical (IsNoetherian.noetherian _)
  have : Module.Finite R (S ⧸ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R S)) := by
    rwa [Ideal.smul_top_eq_map]
  exact .of_finite_quotient_maximalIdeal_smul_top (S := S) S

/-- A finite module over an `I`-adically complete Noetherian ring is `I`-adically complete. -/
theorem IsAdicComplete.of_finite [IsNoetherianRing R] [IsAdicComplete I R] [Module.Finite R M] :
    IsAdicComplete I M where
  toIsHausdorff := IsHausdorff.of_le_jacobson I M (IsAdicComplete.le_jacobson I)
  toIsPrecomplete := IsPrecomplete.of_finite I M

/-- A finite projective module over an adically complete ring is complete, without a
Noetherian hypothesis. -/
theorem IsAdicComplete.of_finite_projective [IsAdicComplete I R] [Module.Finite R M]
    [Module.Projective R M] : IsAdicComplete I M := by
  obtain ⟨n, _, g, _, hg, _⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact { toIsHausdorff := IsHausdorff.of_injective I g hg
          toIsPrecomplete := IsPrecomplete.of_finite I M }

open scoped TensorProduct in
/-- The tensor product of a finite projective module `P` with an `I`-adically complete module `M`
is `I`-adically complete. No completeness of `R` is needed: `P ⊗[R] M` is a direct summand of a
finite power of `M`. -/
theorem IsAdicComplete.tensorProduct_left_of_finite_projective (P : Type*) [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] [IsAdicComplete I M] :
    IsAdicComplete I (P ⊗[R] M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  have : IsAdicComplete I ((Fin n → R) ⊗[R] M) := IsAdicComplete.of_linearEquiv
    ((TensorProduct.comm R _ M).trans (TensorProduct.piScalarRight R R M (Fin n))).symm
  have hfg' : f.rTensor M ∘ₗ g.rTensor M = .id := by
    rw [← LinearMap.rTensor_comp, hfg, LinearMap.rTensor_id]
  exact .of_retract I (g.rTensor M) (f.rTensor M) hfg'

open scoped TensorProduct in
/-- If `S` is an `I`-adically complete `A`-algebra and `T` is a finite projective `A`-algebra, then
`S ⊗[A] T` is `I.map (algebraMap S (S ⊗[A] T))`-adically complete. -/
theorem IsAdicComplete.tensorProduct_of_finite_projective {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (I : Ideal S) [IsAdicComplete I S] (T : Type*) [CommRing T] [Algebra A T]
    [Module.Projective A T] [Module.Finite A T] :
    IsAdicComplete (I.map (algebraMap S (S ⊗[A] T))) (S ⊗[A] T) := by
  have := IsAdicComplete.of_finite_projective I (S ⊗[A] T)
  exact (IsAdicComplete.map_algebraMap_iff I (S ⊗[A] T)).mpr inferInstance

open scoped TensorProduct in
/-- If `S` is an `I`-adically complete `A`-algebra, `T` is a finite projective `A`-algebra, and
`J : Ideal T` extends to the same ideal of `S ⊗[A] T` as `I`, then `S ⊗[A] T` is `J`-adically
complete as a `T`-module (for the right algebra structure). -/
theorem IsAdicComplete.tensorProduct_right_of_finite_projective {A S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] (I : Ideal S) [IsAdicComplete I S] {T : Type*} [CommRing T]
    [Algebra A T] [Module.Projective A T] [Module.Finite A T] (J : Ideal T)
    (hJ : J.map (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := T)).toRingHom =
      I.map (algebraMap S (S ⊗[A] T))) :
    letI : Algebra T (S ⊗[A] T) := Algebra.TensorProduct.rightAlgebra
    IsAdicComplete J (S ⊗[A] T) := by
  let _ : Algebra T (S ⊗[A] T) := Algebra.TensorProduct.rightAlgebra
  have hS := IsAdicComplete.tensorProduct_of_finite_projective (A := A) I T
  exact (IsAdicComplete.map_algebraMap_iff J (S ⊗[A] T)).mp (hJ.symm ▸ hS)

/-- A finite local algebra over a precomplete local ring is precomplete for its own maximal
ideal, without a Noetherian hypothesis. The two maximal-ideal-adic filtrations are cofinal. -/
theorem IsPrecomplete.of_finite_of_isLocalRing (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    IsPrecomplete (IsLocalRing.maximalIdeal S) S := by
  have : IsPrecomplete (IsLocalRing.maximalIdeal R) S := .of_finite _ _
  have : IsPrecomplete ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) S :=
    IsPrecomplete.map_algebraMap_iff.mpr inferInstance
  obtain ⟨n, -, hn⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := S)
  exact IsPrecomplete.of_pow_le_of_pow_le (l := 1) hn (by
    rw [pow_one]
    exact Ideal.map_le_iff_le_comap.mpr
      (Ideal.comap_eq_maximalIdeal_of_isIntegral (IsLocalRing.maximalIdeal S)).ge)

/-- A finite local algebra over a complete Noetherian local ring is complete for its own
maximal ideal. The two maximal-ideal-adic filtrations are cofinal, even when the extension is
ramified. -/
theorem IsAdicComplete.of_finite_of_isLocalRing (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  have : IsNoetherianRing S := .of_finite R S
  exact {
    toIsHausdorff := inferInstance
    toIsPrecomplete := IsPrecomplete.of_finite_of_isLocalRing R S }

/-- A finite local algebra over a complete local ring with finitely generated maximal ideal is
complete for its own maximal ideal. The base ring is automatically Noetherian. -/
theorem TauCeti.IsAdicComplete.of_finite_of_isLocalRing_of_fg (R S : Type*) [CommRing R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (h : (IsLocalRing.maximalIdeal R).FG) [CommRing S] [IsLocalRing S] [Algebra R S]
    [Module.Finite R S] :
    IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have := Ideal.isNoetherianRing_of_isAdicComplete (IsLocalRing.maximalIdeal R) h
  exact .of_finite_of_isLocalRing R S

/-- For a finite projective module, completion agrees with extension of scalars to the
completed ring over any commutative ring. -/
theorem AdicCompletion.ofTensorProduct_bijective_of_finite_projective
    {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (ofTensorProduct I M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨?_, ofTensorProduct_surjective_of_finite I M⟩
  have hs := LinearMap.injective_of_comp_eq_id (g.baseChange (AdicCompletion I R))
    (f.baseChange _) (by rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id])
  intro a b hab
  apply hs
  apply (ofTensorProduct_bijective_of_pi_of_fintype I (Fin n)).injective
  have he := ofTensorProduct_naturality I g
  exact (LinearMap.congr_fun he a).symm.trans
    ((congrArg (map I g) hab).trans (LinearMap.congr_fun he b))

variable {M} in
/-- Linear maps over the completion out of the completion of a finite module are determined by
their values on the image of the module. -/
theorem AdicCompletion.linearMap_ext_of_finite [Module.Finite R M] {P : Type*} [AddCommGroup P]
    [Module (AdicCompletion I R) P] {g₁ g₂ : AdicCompletion I M →ₗ[AdicCompletion I R] P}
    (h : ∀ x, g₁ (of I M x) = g₂ (of I M x)) : g₁ = g₂ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp [ofTensorProduct_tmul, h]
  | add s t hs ht => simp [hs, ht]

/-- The `I`-adic completion of a finite `R`-module is a finite module over the `I`-adic completion
of `R`. No Noetherian hypothesis on `R` is needed. -/
instance AdicCompletion.finite [Module.Finite R M] :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) :=
  Module.Finite.of_surjective (ofTensorProduct I M) (ofTensorProduct_surjective_of_finite I M)

/-- For a finite module `M` over a Noetherian ring `R`, the canonical map
`AdicCompletion I R ⊗[R] M → AdicCompletion I M` is bijective. This is Mathlib's
`AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian` without the assumption that `R`
and `M` are in the same universe. -/
theorem AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherianRing
    [IsNoetherianRing R] [Module.Finite R M] :
    Function.Bijective (ofTensorProduct I M) := by
  -- `M` is isomorphic to a quotient of some `Rⁿ`, which is in the universe of `R`.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let e := f.quotKerEquivOfSurjective hf
  have h := ofTensorProduct_naturality I e.toLinearMap
  have hl : Function.Bijective (map I e.toLinearMap ∘ₗ ofTensorProduct I _) :=
    (congr I e).bijective.comp (ofTensorProduct_bijective_of_finite_of_isNoetherian I _)
  rw [h, LinearMap.coe_comp] at hl
  exact (Function.Bijective.of_comp_iff _ (e.baseChange R (AdicCompletion I R) _ _).bijective).mp hl
