/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock.Quotient
public import TauCeti.RepresentationTheory.Langlands.BelongsToParameter.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Pseudocharacter

/-!
# Parametrization of Hecke quotients of finite codimension

Let the invariant word algebra of a group `Γ` and a group functor `N` act on a module `V` over a
`K`-algebra `H` by `H`-linear endomorphisms, over an algebraically closed field `K`. As in
`TauCeti.RepresentationTheory.Langlands.BelongsToParameter.Basic`, the operators play the role of
the excursion operators of V. Lafforgue. Let `H` be an algebra over a commutative ring `S`, let `V`
be finitely generated over `S`, and let `J` be an ideal of finite codimension in `S`. The space `V`
can have infinite dimension, but `V ⧸ J V` has finite dimension.

In the intended example, due to C. Xue, `V` is the space of all compactly supported automorphic
functions of level `N` over a function field, and not only the space of cusp forms. The ring `S` is
the spherical Hecke algebra at a place `u`. The finiteness of `V` over `S` and the action of the
excursion operators on `V` come from the cohomology of stacks of shtukas. Here they are hypotheses
or data.

The quotient `V ⧸ J V` is the direct sum of the generalized character spaces for finitely many
parameters. If `H` contains an element that acts on `V` as an excursion operator, such as a Hecke
operator at an unramified place, then its only generalized eigenvalue on the summand for a parameter
`c` is the value of the invariant function at `c`. The summand need not be an eigenspace. For a
general group functor `N`, there is one more hypothesis: each character of the invariant word
algebra with a nonzero generalized character space in the quotient is the evaluation at a parameter.
For `GL_d` in characteristic zero this holds, and the summands correspond to conjugacy classes of
semisimple homomorphisms from `Γ` to `GL_d(K)`.

## Main results

* `TauCeti.InvariantWordAlgebra.exists_isInternal_maxGenCharSubmodule_quotientSMulTop` and
  `TauCeti.GeneralLinear.exists_isInternal_maxGenCharSubmodule_quotientSMulTop`: the decomposition
  of `V ⧸ J V`, for general `N` and for `GL_d`.
* `TauCeti.InvariantWordAlgebra.maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace` and
  `TauCeti.GeneralLinear.maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace_trace`: the
  parameter gives the generalized eigenvalues of the Hecke operators. This holds over every
  commutative ring `K`.
* `TauCeti.InvariantWordAlgebra.exists_maxGenCharSubmodule_evalCocycle_linearMap_ne_zero` and
  `TauCeti.GeneralLinear.exists_isSemisimpleRepresentation_maxGenCharSubmodule_linearMap_ne_zero`:
  an `H`-module that receives a nonzero map from `V`, and whose annihilator in `S` has finite
  codimension, has a parameter with the same Hecke eigenvalues. The condition on the annihilator
  holds if the module has finite dimension.

Two more properties of the summands hold for every character, so in particular for the evaluation at
a parameter. The ideal `J` lies in the kernel of the character of `S` that a parameter with a
nonzero summand defines (`AlgHom.le_ker_comp_of_maxGenCharSubmodule_quotientSMulTop_ne_bot`). If the
excursion operators vary continuously on a nonzero vector of a summand, then so do the values of the
invariants at the parameter (`AlgHom.fgContinuous_apply_of_mem_maxGenCharSubmodule`). This is the
hypothesis on the invariants in
`TauCeti.InvariantWordAlgebra.fgContinuous_apply_of_fgContinuous_evalCocycle`, for the continuity of
the parameter.

## References

* C. Xue, *Finiteness of cohomology groups of stacks of shtukas as modules over Hecke algebras, and
  applications*, <https://arxiv.org/abs/1811.09513>, Section 3.6.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
-/

public section

open CategoryTheory Module

universe u v w b

namespace TauCeti.InvariantWordAlgebra

variable {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {q : Γ →* Q} {S H V M : Type*} [Ring H]
  [AddCommGroup V] [Module H V]

section CommRing

variable {K : Type u} [CommRing K] {N : CommAlgCat.{u} K ⥤ GrpCat.{b}}
  {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} K⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n)}
  [Algebra K H] [Module K V] [IsScalarTower K H V]
  {ρ : InvariantWordAlgebra N φ hφ q →ₐ[K] Module.End H V}

/-- **The parameter gives the Hecke eigenvalues.** If the element `z` of `H` acts on `V` as the
excursion operator of the invariant function `f` and the tuple `γ`, then the block of `V ⧸ I V` for
the parameter `c` lies in the generalized eigenspace of `z` for the value of `f` at the tuple of the
elements `c (γ i)`. -/
theorem maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace {I : Ideal H}
    (c : CrossedCocycle ((φ (.of K K)).comp q)) {n : ℕ} {γ : Fin n → Γ} {f : invariants N φ hφ n}
    {z : H} (hz : ∀ v : V, z • v = ρ (ι N φ hφ q γ f) v) :
    ((ρ.quotientSMulTop I).maxGenCharSubmodule (evalCocycle c)).restrictScalars K ≤
      (Algebra.lsmul K K (V ⧸ I • (⊤ : Submodule H V)) z).maxGenEigenspace
        (f.val (.of K K) (c.toSemidirectHom ∘ γ)) := by
  rw [← evalCocycle_ι]
  exact AlgHom.maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace hz _

end CommRing

section Field

variable {K : Type u} [Field K] {N : CommAlgCat.{u} K ⥤ GrpCat.{b}}
  {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} K⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n)}
  [CommRing S] [Algebra K S] [Algebra K H] [Algebra S H] [Module K V] [Module S V]
  [IsScalarTower K S V] [IsScalarTower K H V] [IsScalarTower S H V]
  {ρ : InvariantWordAlgebra N φ hφ q →ₐ[K] Module.End H V}

/-- **Parametrization of a Hecke quotient of finite codimension.** Let `V` be finitely generated
over the commutative ring `S`, and let `J` be an ideal of finite codimension in `S`. Suppose that
each character of the invariant word algebra with a nonzero block in `V ⧸ J V` is the evaluation at
a parameter. Then `V ⧸ J V` is the direct sum of the blocks for finitely many parameters with
distinct evaluations. The block for a parameter `c'` is nonzero if and only if `c'` has the same
evaluation as a parameter of the family. -/
theorem exists_isInternal_maxGenCharSubmodule_quotientSMulTop [IsAlgClosed K] [Module.Finite S V]
    (J : Ideal S) [Module.Finite K (S ⧸ J)]
    (hρ : ∀ χ : InvariantWordAlgebra N φ hφ q →ₐ[K] K,
      (ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule χ ≠ ⊥ →
        ∃ c : CrossedCocycle ((φ (.of K K)).comp q), evalCocycle c = χ) :
    ∃ (n : ℕ) (c : Fin n → CrossedCocycle ((φ (.of K K)).comp q)),
      Function.Injective (fun i ↦ evalCocycle (hφ := hφ) (c i)) ∧
      (∀ c', (ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule (evalCocycle c') ≠ ⊥ ↔
        ∃ i, evalCocycle (hφ := hφ) (c i) = evalCocycle c') ∧
      DirectSum.IsInternal fun i ↦
        (ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule (evalCocycle (c i)) := by
  obtain ⟨n, χ, hinj, hrange, hint⟩ :=
    AlgHom.exists_fin_isInternal_maxGenCharSubmodule_quotientSMulTop
      (fun a b ↦ (Commute.all a b).map ρ) J
  choose c hc using fun i ↦ hρ (χ i) (hrange.subset ⟨i, rfl⟩)
  obtain rfl : (fun i ↦ evalCocycle (c i)) = χ := funext hc
  exact ⟨n, c, hinj, fun c' ↦ (Set.ext_iff.mp hrange (evalCocycle c')).symm, hint⟩

/-- **A module with a nonzero map from `V` has a parameter.** Let `V` be finitely generated over the
commutative ring `S`, and let `g : V →ₗ[H] M` be a nonzero map to an `H`-module. Let the annihilator
`J` of `M` in `S` have finite codimension. This holds if `M` has finite dimension, by
`Module.isNoetherian_quotient_annihilator`. Suppose that each character of the invariant word
algebra with a nonzero block in `V ⧸ J V` is the evaluation at a parameter. Then there is a
parameter `c` such that `M` receives a nonzero map from the block of `V ⧸ J V` for `c`. If an
element of `H` acts on `V` as an element `a` of the invariant word algebra, and on `M` as a scalar,
then the scalar is the evaluation of `a` at `c`. If `a` is the excursion operator of `f` and `γ`,
then this is the value of `f` at the tuple of the elements `c (γ i)`, by
`TauCeti.InvariantWordAlgebra.evalCocycle_ι`. -/
theorem exists_maxGenCharSubmodule_evalCocycle_linearMap_ne_zero [IsAlgClosed K] [Module.Finite S V]
    [AddCommGroup M] [Module K M] [Module S M] [Module H M] [IsScalarTower K S M]
    [IsScalarTower K H M] [IsScalarTower S H M] [Module.Finite K (S ⧸ annihilator S M)]
    {g : V →ₗ[H] M} (hg : g ≠ 0)
    (hρ : ∀ χ : InvariantWordAlgebra N φ hφ q →ₐ[K] K,
      (ρ.quotientSMulTop ((annihilator S M).map (algebraMap S H))).maxGenCharSubmodule χ ≠ ⊥ →
        ∃ c : CrossedCocycle ((φ (.of K K)).comp q), evalCocycle c = χ) :
    ∃ c : CrossedCocycle ((φ (.of K K)).comp q),
      (∃ h : (ρ.quotientSMulTop ((annihilator S M).map (algebraMap S H))).maxGenCharSubmodule
        (evalCocycle c) →ₗ[H] M, h ≠ 0) ∧
      ∀ {a : InvariantWordAlgebra N φ hφ q} {z : H} {μ : K},
        (∀ v : V, z • v = ρ a v) → (∀ m : M, z • m = μ • m) → evalCocycle c a = μ := by
  obtain ⟨χ, ⟨h, hh⟩, hχ⟩ :=
    AlgHom.exists_maxGenCharSubmodule_quotientSMulTop_annihilator_linearMap_ne_zero (S := S)
      (fun a b ↦ (Commute.all a b).map ρ) hg
  obtain ⟨c, rfl⟩ := hρ χ fun hbot ↦ hh <| by
    have := Submodule.subsingleton_iff_eq_bot.mpr hbot
    exact Subsingleton.elim _ _
  exact ⟨c, ⟨h, hh⟩, hχ⟩

end Field

end TauCeti.InvariantWordAlgebra

namespace TauCeti.GeneralLinear

open TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra
open scoped MatrixGroups

variable {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {q : Γ →* Q} {d : ℕ}
  {S H V M : Type*} [Ring H] [AddCommGroup V] [Module H V]

section CommRing

variable {K : Type u} [CommRing K] [Algebra K H] [Module K V] [IsScalarTower K H V]
  {ρ : InvariantWordAlgebra (pointsFunctor (R := K) (H := coordinateHopfAlgebra K d) :
    CommAlgCat.{u} K ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) q →ₐ[K] Module.End H V}

/-- **Hecke eigenvalues are traces.** If the element `z` of `H` acts on `V` as the excursion
operator of the trace at `γ`, then the block of `V ⧸ I V` for `σ` lies in the generalized eigenspace
of `z` for the eigenvalue `tr (σ γ)`. -/
theorem maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace_trace {I : Ideal H}
    (σ : Γ →* GL (Fin d) K) {γ : Γ} {z : H}
    (hz : ∀ v : V, z • v = ρ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) v) :
    ((ρ.quotientSMulTop I).maxGenCharSubmodule (evalInvariantWord K q σ)).restrictScalars K ≤
      (Algebra.lsmul K K (V ⧸ I • (⊤ : Submodule H V)) z).maxGenEigenspace (σ γ).val.trace :=
  evalInvariantWord_ι_traceInvariant (k := K) q σ γ ▸
    AlgHom.maxGenCharSubmodule_quotientSMulTop_le_maxGenEigenspace hz _

end CommRing

section Field

variable {K : Type u} [Field K] [CommRing S] [Algebra K S] [Algebra K H] [Algebra S H]
  [Module K V] [Module S V] [IsScalarTower K S V] [IsScalarTower K H V] [IsScalarTower S H V]
  {ρ : InvariantWordAlgebra (pointsFunctor (R := K) (H := coordinateHopfAlgebra K d) :
    CommAlgCat.{u} K ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) q →ₐ[K] Module.End H V}

/-- **Parametrization of a Hecke quotient for the general linear group.** Let `K` be algebraically
closed of characteristic zero, let `V` be finitely generated over the commutative ring `S`, and let
`J` be an ideal of finite codimension in `S`. Then `V ⧸ J V` is the direct sum of the blocks for
finitely many pairwise non-conjugate semisimple homomorphisms `σ i : Γ →* GL_d(K)`. They represent
the conjugacy classes of all semisimple homomorphisms with a nonzero block. -/
theorem exists_isInternal_maxGenCharSubmodule_quotientSMulTop [IsAlgClosed K] [CharZero K]
    [Module.Finite S V] (J : Ideal S) [Module.Finite K (S ⧸ J)] :
    ∃ (n : ℕ) (σ : Fin n → Γ →* GL (Fin d) K),
      (∀ i, (Representation.ofGL (σ i)).IsSemisimpleRepresentation) ∧
      (∀ i j, (∃ p : GL (Fin d) K, ∀ γ, σ j γ = p * σ i γ * p⁻¹) → i = j) ∧
      (∀ τ : Γ →* GL (Fin d) K, (Representation.ofGL τ).IsSemisimpleRepresentation →
        ((ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule
          (evalInvariantWord K q τ) ≠ ⊥ ↔
            ∃ i, ∃ p : GL (Fin d) K, ∀ γ, τ γ = p * σ i γ * p⁻¹)) ∧
      DirectSum.IsInternal fun i ↦
        (ρ.quotientSMulTop (J.map (algebraMap S H))).maxGenCharSubmodule
          (evalInvariantWord K q (σ i)) := by
  obtain ⟨n, χ, hinj, hrange, hint⟩ :=
    AlgHom.exists_fin_isInternal_maxGenCharSubmodule_quotientSMulTop
      (fun a b ↦ (Commute.all a b).map ρ) J
  choose σ hσ hχ _ using fun i ↦ (χ i).exists_evalInvariantWord_eq_and_forall_exists_conj
  obtain rfl : (fun i ↦ evalInvariantWord K q (σ i)) = χ := funext hχ
  refine ⟨n, σ, hσ, fun i j h ↦ hinj <|
    (evalInvariantWord_eq_iff_exists_conj_eq (hσ i) (hσ j)).mpr h, fun τ hτ ↦ ?_, hint⟩
  simp only [← evalInvariantWord_eq_iff_exists_conj_eq (O := K) (q := q) (hσ _) hτ]
  exact (Set.ext_iff.mp hrange (evalInvariantWord K q τ)).symm

/-- **A module with a nonzero map from `V` has a semisimple parameter.** Let `K` be algebraically
closed of characteristic zero, let `V` be finitely generated over the commutative ring `S`, and let
`g : V →ₗ[H] M` be a nonzero map to an `H`-module. Let the annihilator `J` of `M` in `S` have finite
codimension. This holds if `M` has finite dimension, by `Module.isNoetherian_quotient_annihilator`.
Then there is a semisimple homomorphism `σ : Γ →* GL_d(K)` such that `M` receives a nonzero map from
the block of `V ⧸ J V` for `σ`. If an element of `H` acts on `V` as an element `a`
of the invariant word algebra, and on `M` as a scalar, then the scalar is the evaluation of `a` at
`σ`. If `a` is the excursion operator of the trace at `γ`, then this is `tr (σ γ)`, by
`TauCeti.GeneralLinear.evalInvariantWord_ι_traceInvariant`. -/
theorem exists_isSemisimpleRepresentation_maxGenCharSubmodule_linearMap_ne_zero [IsAlgClosed K]
    [CharZero K] [Module.Finite S V] [AddCommGroup M] [Module K M] [Module S M] [Module H M]
    [IsScalarTower K S M] [IsScalarTower K H M] [IsScalarTower S H M]
    [Module.Finite K (S ⧸ annihilator S M)] {g : V →ₗ[H] M} (hg : g ≠ 0) :
    ∃ σ : Γ →* GL (Fin d) K, (Representation.ofGL σ).IsSemisimpleRepresentation ∧
      (∃ h : (ρ.quotientSMulTop ((annihilator S M).map (algebraMap S H))).maxGenCharSubmodule
        (evalInvariantWord K q σ) →ₗ[H] M, h ≠ 0) ∧
      ∀ {a} {z : H} {μ : K}, (∀ v : V, z • v = ρ a v) → (∀ m : M, z • m = μ • m) →
        evalInvariantWord K q σ a = μ := by
  obtain ⟨χ, hh, hχ⟩ :=
    AlgHom.exists_maxGenCharSubmodule_quotientSMulTop_annihilator_linearMap_ne_zero (S := S)
      (fun a b ↦ (Commute.all a b).map ρ) hg
  obtain ⟨σ, hσ, rfl, -⟩ := χ.exists_evalInvariantWord_eq_and_forall_exists_conj
  exact ⟨σ, hσ, hh, hχ⟩

end Field

end TauCeti.GeneralLinear
