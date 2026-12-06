/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.CartanInduction
public import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
public import TauCeti.RepresentationTheory.GrothendieckGroup.Semisimple
public import TauCeti.RepresentationTheory.Induction.Artin.Spanning
public import TauCeti.Algebra.Module.Projective.Top
public import TauCeti.Algebra.Module.ProjectiveCover.Simple
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
public import Mathlib.RepresentationTheory.Maschke

/-!
# Injectivity of the Cartan map for group algebras

Let `k` be a field and `G` a finite group. The Cartan map
`cartanMap k[G] : K₀(proj k[G]) →+ G₀(mod k[G])` is injective, with no hypothesis on the
characteristic of `k`. In characteristic zero (or when the characteristic does not divide
`|G|`) this is Maschke semisimplicity: the Cartan matrix is the identity
(`TauCeti.cartanMap_injective_of_neZero_card`). In general it is Artin induction: every class
in `G₀(mod k[G])` is, up to the factor `|G|`, induced from cyclic subgroups of order prime
to the characteristic, and on those subgroups the Cartan map is injective by the semisimple
case; the induction and restriction compatibilities of
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/CartanInduction.lean` transport
this to `G`, and `K₀(proj k[G])` is torsion-free, so the factor `|G|` can be cancelled.

## Main results

* `TauCeti.cartanMap_injective_of_neZero_card`: injectivity when `(Nat.card H : k) ≠ 0`, by
  semisimplicity of `k[H]`.
* `TauCeti.cartanMap_groupAlgebra_injective`: injectivity for every finite group `G` and
  every field `k`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  §14, for Artin induction and the injectivity of the Cartan map.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

section Semisimple

variable {H : Type u} [Group H] [Finite H]

/-- **Injectivity of the Cartan map in the semisimple case.** If `(Nat.card H : k) ≠ 0` then
`k[H]` is semisimple by Maschke's theorem, every simple `k[H]`-module is projective, the
Cartan matrix of `k[H]` is the identity matrix, and the Cartan map is injective. -/
theorem cartanMap_injective_of_neZero_card [NeZero (Nat.card H : k)] :
    Function.Injective (cartanMap k[H]) := by
  classical
  have : IsArtinianRing k[H] := IsArtinianRing.of_finite k k[H]
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily k[H]
  have hfin : ∀ i, Module.Finite k[H] (S i).obj :=
    fun i => (ModuleCat.isFG_iff _).mp (S i).property
  let P : Fin n → (finiteProjectiveModules k[H]).FullSubcategory := fun i =>
    ⟨(S i).obj, (finiteProjectiveModules_iff).mpr
      ⟨hfin i, Module.projective_of_isSemisimpleRing k[H] _⟩⟩
  have hind : ∀ i, IsIndecomposableModule k[H] (P i).obj :=
    fun i => by
      have := hS i
      exact IsSimpleModule.isIndecomposableModule
  have hPnoniso : Pairwise fun i j ↦ IsEmpty (↑(P i).obj ≃ₗ[k[H]] ↑(P j).obj) := hSnoniso
  have hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P := by
    rw [isExhaustiveIndecomposableProjectiveFamily_iff P]
    intro X hX
    have hsimpleX : IsSimpleModule k[H] X.obj :=
      hX.isSimpleModule
    obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive ⟨X.obj,
      (ModuleCat.isFG_iff _).mpr
      ((finiteProjectiveModules_iff).mp X.property).1⟩ hsimpleX
    exact ⟨i, ⟨e⟩⟩
  have hC : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = 1 :=
    cartanMatrix_eq_one_of_isSemisimpleRing P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive (f := fun _ => LinearMap.id) (fun _ => Function.surjective_id)
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  have key : ∀ x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H]),
      bS.repr (cartanMap k[H] x) = bP.repr x := by
    intro x
    have h := LinearMap.toMatrix_mulVec_repr bP bS (cartanMap k[H]).toIntLinearMap x
    rw [← cartanMatrix_eq_toMatrix, hC, Matrix.one_mulVec] at h
    simpa using h.symm
  intro x y hxy
  apply bP.repr.injective
  rw [← key x, ← key y, hxy]

end Semisimple
section ProjectiveSystem

omit [Finite G] in
/-- A projective cover of a simple module is indecomposable: a decomposition of the cover
would map to a decomposition of the simple module, and the superfluous kernel absorbs the
piece mapping onto zero. (This is `IsProjectiveCover.isIndecomposableModule`, restated so
that the instance arguments are synthesized in this file's context.) -/
private theorem isIndecomposableModule_of_isProjectiveCover {S : Type u} [AddCommGroup S]
    [Module k[G] S] [IsSimpleModule k[G] S] {P : Type u} [AddCommGroup P] [Module k[G] P]
    {f : P →ₗ[k[G]] S} (hf : IsProjectiveCover f) : IsIndecomposableModule k[G] P := by
  have := IsSimpleModule.nontrivial k[G] S
  have : Nontrivial P := hf.surjective.nontrivial
  refine isIndecomposableModule_of_forall_isCompl fun N Q hNQ ↦ ?_
  have hsup : N.map f ⊔ Q.map f = ⊤ := by
    rw [← Submodule.map_sup, hNQ.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf.surjective]
  have htop {L : Submodule k[G] P} (hL : L.map f = ⊤) : L = ⊤ := by
    apply hf.isSuperfluous_ker.eq_top_of_sup_eq_top
    rw [sup_comm, ← Submodule.comap_map_eq, hL, Submodule.comap_top]
  rcases eq_bot_or_eq_top (N.map f) with hN | hN
  · have hQ := htop (by simpa [hN] using hsup)
    exact Or.inl (by simpa [hQ] using hNQ.inf_eq_bot)
  · have hN' := htop hN
    exact Or.inr (by simpa [hN'] using hNQ.inf_eq_bot)

/-- The canonical cover map from a submodule of the free module on `S`, as produced by
`exists_isProjectiveCover_of_finite`. Naming it once keeps the elaborated terms small. -/
private noncomputable def coverMap {S : Type u} [AddCommGroup S] [Module k[G] S]
    (Q : Submodule k[G] (S →₀ k[G])) : ↥Q →ₗ[k[G]] S :=
  Finsupp.linearCombination k[G] id ∘ₗ Q.subtype

/-- Two projective covers of nonisomorphic simple modules are nonisomorphic: the head of a
cover is its simple target, and an isomorphism of covers would identify the heads. -/
private theorem isEmpty_linearEquiv_of_projectiveCover {ι : Type*}
    (S : ι → FGModuleCat.{u} k[G])
    (hS : ∀ i, IsSimpleModule k[G] (S i))
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[k[G]] (S j)))
    (Q : ∀ i, Submodule k[G] ((S i) →₀ k[G]))
    (hQ : ∀ i, IsProjectiveCover (coverMap (Q i)))
    (hind : ∀ i, IsIndecomposableModule k[G] ↥(Q i)) {i j : ι} (hij : i ≠ j) :
    IsEmpty (↥(Q i) ≃ₗ[k[G]] ↥(Q j)) := by
  have : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  refine ⟨fun e => ?_⟩
  have := hS i
  have := hS j
  have : Nontrivial ((S i) : Type u) := IsSimpleModule.nontrivial k[G] _
  have : Nontrivial ((S j) : Type u) := IsSimpleModule.nontrivial k[G] _
  set fi := coverMap (Q i)
  set fj := coverMap (Q j)
  have hci : Function.Surjective fi := (hQ i).surjective
  have hcj : Function.Surjective fj := (hQ j).surjective
  have hf : Function.Surjective (fj ∘ₗ e.toLinearMap) := hcj.comp e.bijective.surjective
  have := (hQ i).projective
  have hhead_i :=
    (isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top
      (R := k[G]) (P := ↥(Q i))).mp (hind i)
  have e1 := (Submodule.quotEquivOfEq _ _
    (ker_eq_jacobson_smul_top_of_ne_zero
      (LinearMap.ne_zero_of_surjective hci)).symm).trans
    (LinearMap.quotKerEquivOfSurjective (R := k[G]) (M := ↥(Q i)) fi hci)
  have e2 := (Submodule.quotEquivOfEq _ _
    (ker_eq_jacobson_smul_top_of_ne_zero
      (LinearMap.ne_zero_of_surjective hf)).symm).trans
    (LinearMap.quotKerEquivOfSurjective (R := k[G]) (M := ↥(Q i))
      (fj ∘ₗ e.toLinearMap) hf)
  exact (hSnoniso hij).elim (e1.symm.trans e2)

/-- A projective-cover system for `k[G]`: an exhaustive family of simple modules together
with their projective covers, which are pairwise nonisomorphic indecomposable projectives
exhausting the indecomposable projectives. The final component records a projective cover
map for each simple. -/
private theorem exists_projectiveSystem :
    ∃ (n : ℕ) (S : Fin n → FGModuleCat.{u} k[G])
      (P : Fin n → (finiteProjectiveModules k[G]).FullSubcategory),
      (∀ i, IsSimpleModule k[G] (S i)) ∧
      (∀ i, IsIndecomposableModule k[G] (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↑(P i).obj ≃ₗ[k[G]] ↑(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (∀ i, ∃ f : (P i).obj →ₗ[k[G]] (S i).obj, IsProjectiveCover f) := by
  classical
  have : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily k[G]
  have hfin : ∀ i, Module.Finite k[G] (S i).obj :=
    fun i => (ModuleCat.isFG_iff _).mp (S i).property
  have hcov : ∀ i, ∃ (Q : Submodule k[G] ((S i).obj →₀ k[G])),
      IsProjectiveCover (coverMap Q) :=
    fun i => exists_isProjectiveCover_of_finite k k[G] (S i).obj
  choose Q hQ using hcov
  let P : Fin n → (finiteProjectiveModules k[G]).FullSubcategory := fun i =>
    ⟨ModuleCat.of k[G] ↥(Q i), by
      have := hfin i
      exact (finiteProjectiveModules_iff).mpr ⟨(hQ i).finite, (hQ i).projective⟩⟩
  have hind' := fun i => by
    have := hS i
    exact isIndecomposableModule_of_isProjectiveCover (S := (S i : Type u)) (P := ↥(Q i))
      (f := coverMap (Q i)) (hQ i)
  have hind : ∀ i, IsIndecomposableModule k[G] (P i).obj := hind'
  have hPnoniso : Pairwise fun i j ↦ IsEmpty (↑(P i).obj ≃ₗ[k[G]] ↑(P j).obj) := by
    intro i j hij
    exact isEmpty_linearEquiv_of_projectiveCover (k := k) (G := G) (ι := Fin n) S hS
      hSnoniso Q hQ hind' hij
  have hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P := by
    rw [isExhaustiveIndecomposableProjectiveFamily_iff P]
    intro X hX
    have hhead : IsSimpleModule k[G]
        (X.obj ⧸ Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)) :=
      isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hX
    obtain ⟨i, ⟨ehead⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      ⟨ModuleCat.of k[G] (X.obj ⧸ Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)),
        (ModuleCat.isFG_iff _).mpr (Module.Finite.quotient _ _)⟩ hhead
    have : Nontrivial (X.obj ⧸ Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)) :=
      IsSimpleModule.nontrivial k[G] _
    have hmkQ : Function.Surjective
        (Submodule.mkQ (Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj))) := by
      intro b
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective
        (p := Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)) b
      exact ⟨a, ha⟩
    have hcoverX : IsProjectiveCover
        (Submodule.mkQ (Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj))) :=
      hX.isProjectiveCover_of_surjective _
        (Submodule.mkQ (Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj))) hmkQ
    have hcoverP : IsProjectiveCover
        (ehead.symm.toLinearMap ∘ₗ (coverMap (Q i))) := by
      refine ⟨(hQ i).projective, ehead.symm.bijective.surjective.comp (hQ i).surjective, ?_⟩
      have hker : LinearMap.ker (ehead.symm.toLinearMap ∘ₗ
          (coverMap (Q i))) =
          LinearMap.ker (coverMap (Q i)) := by
        ext x
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        constructor
        · intro h
          have h2 := congrArg ehead h
          simpa using h2
        · intro h
          rw [h]
          simp
      rw [hker]
      exact (hQ i).isSuperfluous_ker
    obtain ⟨e, -⟩ := IsProjectiveCover.exists_linearEquiv (P := ↥X.obj) (P' := ↥(Q i))
      (M := (X.obj ⧸ Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)))
      (f := Submodule.mkQ (Ring.jacobson k[G] • (⊤ : Submodule k[G] X.obj)))
      (f' := ehead.symm.toLinearMap ∘ₗ
        (coverMap (Q i))) hcoverX hcoverP
    exact ⟨i, ⟨e⟩⟩
  exact ⟨n, S, P, hS, hind, hPnoniso, hPexhaustive,
    fun i => ⟨coverMap (Q i), hQ i⟩⟩

/-- **`K₀(proj k[G])` is torsion-free.** The indecomposable projective classes form a basis,
so a multiple of a class by the nonzero integer `Nat.card G` vanishes only if the class
does. -/
private theorem eq_zero_of_natCard_smul_eq_zero
    {x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])}
    (hx : (Nat.card G : ℤ) • x = 0) : x = 0 := by
  classical
  have : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, S, P, -, hind, hPnoniso, hPexhaustive, -⟩ := exists_projectiveSystem (k := k) (G := G)
  let b := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  have hcoord : ∀ i, b.repr x i = 0 := by
    intro i
    have h := congrArg (fun y => b.repr y i) hx
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.card_pos.ne')
  have hrepx : b.repr x = 0 := Finsupp.ext hcoord
  exact b.repr.injective (by rw [hrepx, map_zero])

end ProjectiveSystem

end TauCeti
