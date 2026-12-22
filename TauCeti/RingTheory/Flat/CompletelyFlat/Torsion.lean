/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RingTheory.Flat.CompletelyFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.CategoryTheory.Monoidal.Tor.Basic

/-!
# Complete flatness and power torsion modules

Let `I` be an ideal of a commutative ring `A`. An `A`-module `M` is `I`-completely flat
(`TauCeti.DerivedDeRham.IsCompletelyFlatModule`) when the higher `Tor_n^A(M, A/I)` vanish and
`A/I ⊗_A M` is flat over `A/I`. We prove that this holds exactly when the higher `Tor_n^A(M, N)`
vanish for every `A`-module `N` killed by `I`, and exactly when they vanish for every `I`-power
torsion module `N`, that is, when `M ⊗^L_A N` is discrete for all these `N`. No finiteness is asked
of `I`; an element of `N` is `I`-power torsion when some power of `I` kills it.

For `N` killed by `I`, shift dimensions along free presentations of `N` over `A/I`: the higher `Tor`
of `M` with a free `A/I`-module vanish, and flatness of `A/I ⊗_A M` over `A/I` gives the vanishing
of `Tor_1^A(M, N)`. For `N` killed by a power of `I`, filter `N` by the submodules `I^k N`. An
arbitrary `I`-power torsion module is the increasing union of its submodules killed by the powers of
`I`, and `Tor` commutes with filtered colimits.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`: the criterion by modules
  killed by `I`.
* `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_primaryComponent_eq_top`: the criterion
  by `I`-power torsion modules.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

open CategoryTheory Limits TensorProduct MonoidalCategory

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {M : ModuleCat.{u} A}

/-- For a map `g` of `B`-modules, `g ⊗_A M` is injective exactly when `g ⊗_B (B ⊗_A M)` is. -/
private lemma rTensor_restrictScalars_injective_iff (B : Type u) [CommRing B] [Algebra A B]
    {K P : Type u} [AddCommGroup K] [AddCommGroup P] [Module A K]
    [Module A P] [Module B K] [Module B P] [IsScalarTower A B K] [IsScalarTower A B P]
    (g : K →ₗ[B] P) :
    Function.Injective ((g.restrictScalars A).rTensor M) ↔
      Function.Injective (g.rTensor (B ⊗[A] M)) := by
  let eK := AlgebraTensorModule.cancelBaseChange A B B K M
  let eP := AlgebraTensorModule.cancelBaseChange A B B P M
  have h : (g.restrictScalars A).rTensor M ∘ eK = eP ∘ g.rTensor (B ⊗[A] M) := by
    funext x
    simp only [Function.comp_apply]
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k y =>
      induction y with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul b m => simp [eK, eP]
  rw [← Function.Injective.of_comp_iff' _ eK.bijective, h,
    Function.Injective.of_comp_iff eP.injective]

/-- A short exact sequence of `B`-modules is a short exact sequence of `A`-modules. -/
private lemma shortExact_restrictScalars {B K P N : Type u} [CommRing B] [Algebra A B]
    [AddCommGroup K] [AddCommGroup P] [AddCommGroup N] [Module A K] [Module A P] [Module A N]
    [Module B K] [Module B P] [Module B N] [IsScalarTower A B K] [IsScalarTower A B P]
    [IsScalarTower A B N] {j : K →ₗ[B] P} {p : P →ₗ[B] N} (hj : Function.Injective j)
    (hjp : Function.Exact j p) (hp : Function.Surjective p) :
    (ModuleCat.shortComplexOfCompEqZero (j.restrictScalars A) (p.restrictScalars A)
      (LinearMap.ext hjp.apply_apply_eq_zero)).ShortExact :=
  ModuleCat.shortComplex_shortExact _ hjp hj hp

/-- The higher `Tor` of a completely flat module with a free `A/I`-module vanish. -/
private lemma isZero_Tor_succ_finsupp_quotient (h : IsCompletelyFlatModule A I M) (n : ℕ)
    (ι : Type u) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A (ι →₀ (A ⧸ I)))).obj M) := by
  let f := algebraMap A (A ⧸ I)
  -- The action of `A` by restriction of scalars from `A/I` agrees with the given one.
  let e₁ : (ModuleCat.restrictScalars f).obj (.of (A ⧸ I) (A ⧸ I)) ≅ .of A (A ⧸ I) :=
    LinearEquiv.toModuleIso
      { AddEquiv.refl (A ⧸ I) with map_smul' := fun a x ↦ algebraMap_smul (A ⧸ I) a x }
  let e₂ : .of A (ι →₀ (A ⧸ I)) ≅ (ModuleCat.restrictScalars f).obj (.of (A ⧸ I) (ι →₀ (A ⧸ I))) :=
    LinearEquiv.toModuleIso
      { AddEquiv.refl (ι →₀ (A ⧸ I)) with
        map_smul' := fun a x ↦ (algebraMap_smul (A ⧸ I) a x).symm }
  have h₀ := ((isCompletelyFlatModule_iff.1 h).1 (n + 1) n.succ_pos).of_iso
    (torIsoSwap _ _ _ _)
  exact (ModuleCat.isZero_Tor_restrictScalars_of_projective f (.of (A ⧸ I) (ι →₀ (A ⧸ I))) M (n + 1)
    (h₀.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₁).app M))).of_iso
      (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₂).app M)

/-- The higher `Tor` of a completely flat module with an `A/I`-module vanish. -/
private lemma isZero_Tor_succ_of_module_quotient (h : IsCompletelyFlatModule A I M) (n : ℕ)
    (N : Type u) [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) := by
  have hS := shortExact_restrictScalars (A := A)
    (LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N))).injective_subtype
    (LinearMap.exact_subtype_ker_map _) (Finsupp.linearCombination_id_surjective (A ⧸ I) N)
  induction n generalizing N with
  | zero =>
    have := (isCompletelyFlatModule_iff.1 h).2
    exact hS.isZero_Tor_one_X₃ M (isZero_Tor_succ_finsupp_quotient h 0 N)
      ((rTensor_restrictScalars_injective_iff (A ⧸ I) _).2
        (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)))
  | succ n ih =>
    exact hS.isZero_Tor_succ_X₃ M (isZero_Tor_succ_finsupp_quotient h (n + 1) N)
      (ih (LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N)))
        (shortExact_restrictScalars (Submodule.injective_subtype _)
          (LinearMap.exact_subtype_ker_map _) (Finsupp.linearCombination_id_surjective _ _)))

/-- The higher `Tor` of a completely flat module with a module killed by a power of `I` vanish. -/
private lemma isZero_Tor_succ_of_isTorsionBySet_pow (h : IsCompletelyFlatModule A I M) (n k : ℕ)
    (N : Type u) [AddCommGroup N] [Module A N]
    (hN : Module.IsTorsionBySet A N (I ^ k : Ideal A)) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) := by
  have key (N : Type u) [AddCommGroup N] [Module A N] (hN : Module.IsTorsionBySet A N I) :
      IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) :=
    letI := hN.module
    haveI := hN.isScalarTower (S := A)
    isZero_Tor_succ_of_module_quotient h n N
  induction k generalizing N with
  | zero =>
    refine key N fun x a ↦ ?_
    have hx : (1 : A) • x = 0 := @hN x ⟨1, by simp⟩
    rw [← one_smul A x, hx, smul_zero]
  | succ k ih =>
    let K : Submodule A N := I • ⊤
    have hS : (ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ (by ext; simp)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ K) K.injective_subtype
        K.mkQ_surjective
    refine hS.isZero_Tor_X₂ M (ih K ?_) (key (N ⧸ K) ?_)
    · rintro ⟨x, hx⟩ ⟨a, ha⟩
      refine Subtype.ext ?_
      change a • x = 0
      induction hx using Submodule.smul_induction_on' with
      | smul b hb y _ =>
        rw [smul_smul]
        exact @hN y ⟨a * b, by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb⟩
      | add y _ z _ hy hz => rw [smul_add, hy, hz, add_zero]
    · intro x a
      obtain ⟨x, rfl⟩ := K.mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero K).2 (Submodule.smul_mem_smul a.property trivial)

/-- The higher `Tor` of a completely flat module with an `I`-power torsion module vanish. -/
theorem IsCompletelyFlatModule.isZero_Tor_of_primaryComponent_eq_top
    (h : IsCompletelyFlatModule A I M) {N : ModuleCat.{u} A} (hN : I.primaryComponent N = ⊤)
    {n : ℕ} (hn : 0 < n) : IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine IsZero.of_iso ?_ (torIsoSwap _ _ _ _)
  let K (k : ℕ) : Submodule A N := Submodule.torsionBySet A N (I ^ k : Ideal A)
  have hK : Monotone K := fun i j hij ↦
    Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hij)
  have htop : ⨆ k, K k = ⊤ := hN
  have := isZero_Tor_of_isColimit (ModuleCat.submoduleCoconeIsColimit K hK ⊤ htop) M
      (n := n + 1) fun k ↦ by
    rw [ModuleCat.submoduleFunctor_obj]
    exact isZero_Tor_succ_of_isTorsionBySet_pow h n k (K k)
      (Submodule.torsionBySet_isTorsionBySet _)
  rw [ModuleCat.submoduleCocone_pt] at this
  exact this.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso
    (Submodule.topEquiv (R := A) (M := N)).symm.toModuleIso).app M)

/-- If `Tor_1^A(M, N)` vanishes for every module `N` killed by `I`, then `A/I ⊗_A M` is flat over
`A/I`. -/
private lemma flat_of_forall_isZero_Tor_one (h : ∀ N : ModuleCat.{u} A,
    Module.IsTorsionBySet A N I → IsZero (((Tor (ModuleCat.{u} A) 1).obj M).obj N)) :
    Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M) := by
  refine Module.Flat.iff_rTensor_injective'.2 fun J ↦ ?_
  have hS : (ModuleCat.shortComplexOfCompEqZero (J.subtype.restrictScalars A)
      (J.mkQ.restrictScalars A) (LinearMap.ext fun x : J ↦
        (Submodule.Quotient.mk_eq_zero J).2 x.property)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ J) J.injective_subtype
      J.mkQ_surjective
  have hinj := hS.rTensor_injective_of_isZero_Tor_one M ((h _ fun x a ↦ by
    obtain ⟨x, rfl⟩ := J.mkQ_surjective x
    rw [← algebraMap_smul (A ⧸ I), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 a.property, zero_smul]).of_iso (torIsoSwap _ _ _ _))
  exact (rTensor_restrictScalars_injective_iff (A ⧸ I) J.subtype).1 hinj

/-- **Complete flatness by modules killed by `I`.** An `A`-module `M` is `I`-completely flat exactly
when `Tor_n^A(M, N) = 0` for every `n > 0` and every `A`-module `N` killed by `I`. -/
theorem isCompletelyFlatModule_iff_forall_isTorsionBySet :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, Module.IsTorsionBySet A N I →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  refine ⟨fun h N hN n hn ↦ ?_, fun h ↦ isCompletelyFlatModule_iff.2
    ⟨h _ fun x a ↦ by
      rw [← algebraMap_smul (A ⧸ I), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 a.property, zero_smul], flat_of_forall_isZero_Tor_one
      fun N hN ↦ h N hN 1 one_pos⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (isZero_Tor_succ_of_isTorsionBySet_pow h n 1 N (by rwa [pow_one])).of_iso
    (torIsoSwap _ _ _ _)

/-- **Complete flatness by `I`-power torsion modules.** An `A`-module `M` is `I`-completely flat
exactly when `Tor_n^A(M, N) = 0` for every `n > 0` and every `I`-power torsion `A`-module `N`, that
is, every `N` each of whose elements is killed by a power of `I`. -/
theorem isCompletelyFlatModule_iff_forall_primaryComponent_eq_top :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, I.primaryComponent N = ⊤ →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  refine ⟨fun h N hN n hn ↦ h.isZero_Tor_of_primaryComponent_eq_top hN hn,
    fun h ↦ isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN ↦ h N ?_⟩
  refine top_le_iff.1 (le_trans ?_ (le_iSup _ 1))
  intro x _
  rw [pow_one]
  exact (Submodule.mem_torsionBySet_iff _ _).2 fun a ↦ @hN x a

end TauCeti.DerivedDeRham
