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
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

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
    (torSwapIso _ _ _ _)
  exact (ModuleCat.isZero_Tor_restrictScalars_of_projective f (.of (A ⧸ I) (ι →₀ (A ⧸ I))) M (n + 1)
    (h₀.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₁).app M))).of_iso
      (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₂).app M)

/-- The higher `Tor` of a completely flat module with an `A/I`-module vanish. -/
private lemma isZero_Tor_succ_of_module_quotient (h : IsCompletelyFlatModule A I M) (n : ℕ)
    (N : Type u) [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) := by
  -- A free presentation of an `A/I`-module, viewed as a short exact sequence of `A`-modules.
  have hS (N : Type u) [AddCommGroup N] [Module A N] [Module (A ⧸ I) N]
      [IsScalarTower A (A ⧸ I) N] :
      (ModuleCat.shortComplexOfCompEqZero
        (M := LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N)))
        ((LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N))).subtype.restrictScalars A)
        ((Finsupp.linearCombination (A ⧸ I) (id : N → N)).restrictScalars A)
        (LinearMap.ext (LinearMap.exact_subtype_ker_map _).apply_apply_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map _)
      (Submodule.injective_subtype _) (Finsupp.linearCombination_id_surjective _ _)
  induction n generalizing N with
  | zero =>
    have := (isCompletelyFlatModule_iff.1 h).2
    exact (hS N).isZero_Tor_one_X₃ M (isZero_Tor_succ_finsupp_quotient h 0 N)
      ((LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars M _).1
        (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)))
  | succ n ih =>
    exact (hS N).isZero_Tor_succ_X₃ M (isZero_Tor_succ_finsupp_quotient h (n + 1) N)
      (ih (LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N))))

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
  | zero => exact key N (Module.isTorsionBySet_of_subset (by simp) hN)
  | succ k ih =>
    let K : Submodule A N := I • ⊤
    have hS : (ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ (by ext; simp)).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ K) K.injective_subtype
        K.mkQ_surjective
    refine hS.isZero_Tor_X₂ M (ih K ?_) (key (N ⧸ K) ?_)
    · rintro ⟨x, hx⟩ ⟨a, ha⟩
      rw [← Subtype.coe_inj, Submodule.coe_smul_of_tower, Submodule.coe_zero, Submodule.coe_mk]
      induction hx using Submodule.smul_induction_on' with
      | smul b hb y _ =>
        rw [smul_smul]
        exact @hN y ⟨a * b, by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb⟩
      | add y _ z _ hy hz => rw [smul_add, hy, hz, add_zero]
    · exact Module.isTorsionBySet_quotient_ideal_smul N I

/-- The higher `Tor` of a completely flat module with an `I`-power torsion module vanish. -/
theorem IsCompletelyFlatModule.isZero_Tor_of_primaryComponent_eq_top
    (h : IsCompletelyFlatModule A I M) {N : ModuleCat.{u} A} (hN : I.primaryComponent N = ⊤)
    {n : ℕ} (hn : 0 < n) : IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine IsZero.of_iso ?_ (torSwapIso _ _ _ _)
  let K (k : ℕ) : Submodule A N := Submodule.torsionBySet A N (I ^ k : Ideal A)
  have hK : Monotone K := fun i j hij ↦
    Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hij)
  have htop : ⨆ k, K k = ⊤ := by simpa only [Ideal.primaryComponent] using hN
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
  have hinj := hS.rTensor_injective_of_isZero_Tor_one M
    ((h _ (I.isTorsionBySet_of_isScalarTower ((A ⧸ I) ⧸ J))).of_iso (torSwapIso _ _ _ _))
  exact (LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars M J.subtype).2 hinj

/-- **Complete flatness by modules killed by `I`.** An `A`-module `M` is `I`-completely flat exactly
when `Tor_n^A(M, N) = 0` for every `n > 0` and every `A`-module `N` killed by `I`. -/
theorem isCompletelyFlatModule_iff_forall_isTorsionBySet :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, Module.IsTorsionBySet A N I →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  refine ⟨fun h N hN n hn ↦ ?_, fun h ↦ isCompletelyFlatModule_iff.2
    ⟨h _ (I.isTorsionBySet_of_isScalarTower (A ⧸ I)), flat_of_forall_isZero_Tor_one
      fun N hN ↦ h N hN 1 one_pos⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (isZero_Tor_succ_of_isTorsionBySet_pow h n 1 N (by rwa [pow_one])).of_iso
    (torSwapIso _ _ _ _)

/-- **Complete flatness by `I`-power torsion modules.** An `A`-module `M` is `I`-completely flat
exactly when `Tor_n^A(M, N) = 0` for every `n > 0` and every `I`-power torsion `A`-module `N`, that
is, every `N` each of whose elements is killed by a power of `I`. -/
theorem isCompletelyFlatModule_iff_forall_primaryComponent_eq_top :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, I.primaryComponent N = ⊤ →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  refine ⟨fun h N hN n hn ↦ h.isZero_Tor_of_primaryComponent_eq_top hN hn,
    fun h ↦ isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN ↦ h N ?_⟩
  refine eq_top_iff.2 fun x _ ↦ (I.primaryComponent_mem N x).2 ⟨1, ?_⟩
  rw [pow_one]
  exact (Submodule.mem_torsionBySet_iff _ _).2 fun a ↦ @hN x a

end TauCeti.DerivedDeRham
