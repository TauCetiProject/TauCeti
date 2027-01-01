/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Flat.CompletelyFlat
import Mathlib.RingTheory.AdicCompletion.Exactness
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat.Completion
import TauCeti.RingTheory.AdicCompletion.Flat.Kernel
import TauCeti.RingTheory.AdicCompletion.Orthonormalizable
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion
import TauCeti.RingTheory.Flat.Extensions

/-!
# Complete flatness from flat reductions

Let `K` be an ideal of a commutative ring `A` and `M` an `A`-module whose reductions `M ⧸ K ^ n M`
are flat over `A ⧸ K ^ n` for all `n ≥ 1`. We show that `M` is `K`-completely flat in two cases:

* `K = (r)`, `A` has bounded `r`-power torsion, and `M` is `r`-adically separated. For `r = p` this
  is Lemma 4.7(2) of Bhatt, Morrow and Scholze, who assume that `M` is complete with bounded
  `p`-power torsion.
* `K = (r) + I`, where `I` is a finitely generated projective ideal and `A ⧸ I` has bounded
  `r`-power torsion, and `M` is `K`-adically complete. For instance `K = (p) + I` for a bounded
  prism `(A, I)`.

Over a noetherian ring a complete `M` is even flat, by
`Module.Flat.of_forall_flat_quotient_pow_of_isAdicComplete`.

The bound on the torsion of `A` cannot be omitted. Let `A = ℤ_p ⋉ ℚ_p/ℤ_p` be the trivial
square-zero extension and `M = ℤ_p`, a quotient of `A`. Since `p` acts surjectively on `ℚ_p/ℤ_p`,
the reductions of `M` are those of `A`, and `M` is `p`-adically complete. But
`Tor₂(M, A ⧸ p) ≠ 0`.

In the second case, separatedness does not suffice. Let `A = k[x, y]`, `K = (x, y)`, and let `M` be
the kernel of a surjection from a completed free module `P` onto `k[x, y, 1/(xy)] ⧸ (k[x, y, 1/x] +
k[x, y, 1/y])`. Then `M` is separated with the reductions of `P`, but `Tor₁(M, A ⧸ K) ≠ 0`.

## Proof

Completed free modules are completely flat, by
`TauCeti.DerivedDeRham.IsCompletelyFlatModule.adicCompletion`; this uses the bound on the torsion.
A complete module `M` is a quotient of a completed free module `F`. Since the reductions of `M` are
flat, the kernel `N` of `F → M` is again complete with flat reductions, and `N ∩ K F = K N`
(`LinearMap.ker_inf_pow_smul_top_eq`). The latter gives `Tor₁(M, A ⧸ K) = 0`, and the
former allows to shift dimensions.

A separated module `M` embeds into its `r`-adic completion `H`, which has the same reductions and is
thus completely flat. Hence the elements of `H` killed by `r` are combinations of elements `a • z`
with `a r = 0`, and these lie in `M` since `H = M + r H`. So `r` acts bijectively on `H ⧸ M`, all
`Torₙ(H ⧸ M, A ⧸ r)` vanish, and `M` is completely flat as well.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlatModule_of_isHausdorff`: the case `K = (r)`.
* `TauCeti.DerivedDeRham.isCompletelyFlatModule_sup_of_isAdicComplete`: the case `K = (r) + I`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral `p`-adic
  Hodge theory*, Publ. Math. IHÉS 129 (2019), Lemma 4.7.
* A. Yekutieli, *Flatness and completion revisited*, arXiv:1606.01832v3, Theorem 5.9, for weakly
  proregular ideals.
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct

universe u

namespace TauCeti.DerivedDeRham

open _root_.Module

variable {A : Type u} [CommRing A] {K : Ideal A}

/-- Let `π : F → M` be surjective with `ker π ∩ K F ⊆ K (ker π)`. Then `Tor₁(M, A ⧸ K)` vanishes
if `Tor₁(F, A ⧸ K)` does. -/
private theorem isZero_Tor_one_of_ker_inf_le {F M : Type u} [AddCommGroup F] [Module A F]
    [AddCommGroup M] [Module A M] {π : F →ₗ[A] M} (hπ : Function.Surjective π)
    (h : LinearMap.ker π ⊓ K • ⊤ ≤ K • LinearMap.ker π)
    (hF : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A F)).obj (.of A (A ⧸ K)))) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A M)).obj (.of A (A ⧸ K))) := by
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π))
    (LinearMap.exact_subtype_ker_map π) (Submodule.subtype_injective _) hπ
  exact hS.isZero_Tor_one_X₃ _ hF ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp
    (π.lTensor_quotient_subtype_ker_injective h))

/-- A complete module is a quotient of a completed free module. -/
private theorem exists_surjective_of_isAdicComplete (M : Type u) [AddCommGroup M] [Module A M]
    [IsAdicComplete K M] : ∃ π : AdicCompletion K (M →₀ A) →ₗ[A] M, Function.Surjective π :=
  ⟨(AdicCompletion.ofLinearEquiv K M).symm ∘ₗ
    (AdicCompletion.map K (Finsupp.linearCombination A id)).restrictScalars A,
    (AdicCompletion.ofLinearEquiv K M).symm.surjective.comp
      (AdicCompletion.map_surjective K (Finsupp.linearCombination_id_surjective A M))⟩

/-- **Vanishing of `Tor` from flat reductions.** Let `K` be finitely generated, and assume that the
completed free modules are `K`-completely flat. Then the higher `Tor` of `M` with `A ⧸ K` vanishes
for every complete `M` with flat reductions, by dimension shifting. -/
private theorem isZero_Tor_succ_of_isAdicComplete (hK : K.FG)
    (hfree : ∀ X : Type u, IsCompletelyFlatModule A K (.of A (AdicCompletion K (X →₀ A))))
    (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] [IsAdicComplete K M]
    [∀ m, Flat (A ⧸ K ^ m) (M ⧸ K ^ m • (⊤ : Submodule A M))] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A M)).obj (.of A (A ⧸ K))) := by
  have (X : Type u) : IsOrthonormalizable K (AdicCompletion K (X →₀ A)) := .adicCompletion hK
  induction n generalizing M with
  | zero =>
    obtain ⟨π, hπ⟩ := exists_surjective_of_isAdicComplete (K := K) M
    refine isZero_Tor_one_of_ker_inf_le hπ ?_
      ((isCompletelyFlatModule_iff.mp (hfree M)).1 1 one_pos)
    simpa using (LinearMap.ker_inf_pow_smul_top_eq hK hπ 1).le
  | succ n ih =>
    obtain ⟨π, hπ⟩ := exists_surjective_of_isAdicComplete (K := K) M
    have := LinearMap.isAdicComplete_ker (π := π) hK
    have (m : ℕ) := LinearMap.flat_quotient_pow_smul_top_ker hK hπ m
    exact (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
      (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π))
      (LinearMap.exact_subtype_ker_map π) (Submodule.subtype_injective _) hπ).isZero_Tor_succ_X₃ _
        ((isCompletelyFlatModule_iff.mp (hfree M)).1 (n + 2) n.succ.succ_pos) (ih _)

/-- **Flat reductions imply complete flatness**, for the ideal `(r) + I`. Let `I` be a finitely
generated projective ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`, for
instance `r = p` for a bounded prism `(A, I)`. Let `M` be an `(r, I)`-adically complete module whose
reductions modulo `((r) + I) ^ n` are flat for all `n ≥ 1`. Then `M` is `(r, I)`-completely flat. -/
theorem isCompletelyFlatModule_sup_of_isAdicComplete {I : Ideal A} {r : A} {k : ℕ}
    [Module.Finite A I] [Module.Projective A I] {M : ModuleCat.{u} A}
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) [IsAdicComplete (Ideal.span {r} ⊔ I) M]
    (hflat : ∀ n, 0 < n → Flat (A ⧸ (Ideal.span {r} ⊔ I) ^ n)
      ((A ⧸ (Ideal.span {r} ⊔ I) ^ n) ⊗[A] M)) :
    IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M := by
  have hK : (Ideal.span {r} ⊔ I).FG :=
    (Submodule.fg_span_singleton r).sup (Module.Finite.iff_fg.1 inferInstance)
  generalize h : Ideal.span {r} ⊔ I = K at *
  have hM (n : ℕ) : Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M)) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have : Subsingleton (M ⧸ K ^ 0 • (⊤ : Submodule A M)) := by
        simp [Submodule.Quotient.subsingleton_iff]
      infer_instance
    · have := hflat n hn
      exact .of_linearEquiv ((quotTensorEquivQuotSMul M (K ^ n)).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective).symm
  refine isCompletelyFlatModule_iff.mpr ⟨fun n hn ↦ ?_, pow_one K ▸ hflat 1 one_pos⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  refine isZero_Tor_succ_of_isAdicComplete hK (fun X ↦ ?_) n M
  subst h
  exact (isCompletelyFlatModule_of_flat (.of A (X →₀ A))).adicCompletion hk

/-! ### Separated modules, for a principal ideal -/

/-- The case of a complete module in `isCompletelyFlatModule_of_isHausdorff`. -/
private theorem isCompletelyFlatModule_of_isAdicComplete {r : A} {M : ModuleCat.{u} A}
    (hA : ∃ k : ℕ, ∀ (a : A) (n : ℕ), r ^ n * a = 0 → r ^ k * a = 0)
    [IsAdicComplete (Ideal.span {r}) M]
    (hflat : ∀ n, 0 < n →
      Flat (A ⧸ Ideal.span {r} ^ n) ((A ⧸ Ideal.span {r} ^ n) ⊗[A] M)) :
    IsCompletelyFlatModule A (Ideal.span {r}) M := by
  obtain ⟨k, hk⟩ := hA
  have h : Ideal.span {r} ⊔ (⊥ : Ideal A) = Ideal.span {r} := sup_bot_eq _
  have : IsAdicComplete (Ideal.span {r} ⊔ (⊥ : Ideal A)) M := by rwa [h]
  rw [← h]
  exact isCompletelyFlatModule_sup_of_isAdicComplete (k := k)
    (fun n x hx ↦ by simpa using hk x n (by simpa using hx)) (by rwa [h])

/-- If `r` acts bijectively on `C`, then `Torₙ(C, A ⧸ r) = 0` for `n ≥ 1`: this is `Tor` over
`A[1/r]`, and `A[1/r] ⊗ A ⧸ r = 0`. -/
private theorem isZero_Tor_succ_of_bijective_smul {r : A} {C : Type u} [AddCommGroup C] [Module A C]
    (h : Function.Bijective fun c : C ↦ r • c) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A C)).obj (.of A (A ⧸ Ideal.span {r}))) := by
  let S := Submonoid.powers r
  have : IsLocalizedModule S (.id : C →ₗ[A] C) :=
    { map_units := by
        rintro ⟨_, m, rfl⟩
        rw [map_pow]
        exact ((Module.End.isUnit_iff _).mpr h).pow m
      surj := fun c ↦ ⟨(c, 1), one_smul _ c⟩
      exists_of_eq := fun h ↦ ⟨1, congrArg _ h⟩ }
  let N := LocalizedModule S C
  let e : (ModuleCat.restrictScalars (algebraMap A (Localization S))).obj (.of _ N) ≅ .of A C :=
    ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := Localization S) N ≪≫
      (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S C) .id).toModuleIso
  refine IsZero.of_iso ?_ (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e.symm).app _)
  have hf : (algebraMap A (Localization S)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ S)
  refine (ModuleCat.isZero_Tor_restrictScalars_iff _ hf _ _ (n + 1)).mpr ?_
  have : Subsingleton (Localization S ⊗[A] (A ⧸ Ideal.span {r})) :=
    subsingleton_tensorProduct_of_isTorsionBySet_right (I := Ideal.span {r}) (by
      rw [Ideal.smul_top_eq_map, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top.mpr (IsLocalization.map_units _
          (⟨r, Submonoid.mem_powers r⟩ : S)), Submodule.restrictScalars_top])
      ((Ideal.span {r}).isTorsionBySet_of_isScalarTower _)
  have := ModuleCat.subsingleton_of_isZero ((ModuleCat.isZero_of_subsingleton
    (.of (Localization S) (Localization S ⊗[A] (A ⧸ Ideal.span {r})))).of_iso
      (ModuleCat.extendScalarsAlgebraMapIso (S := Localization S)
        (.of A (A ⧸ Ideal.span {r}))))
  exact (ModuleCat.isZero_Tor_succ_of_flat _ _ n).of_iso (((torSwapIso _ (n + 1)).app _).app _)

/-- If `Tor₁(A ⧸ r, N) = 0`, every element of `N` killed by `r` is a combination of elements `a • z`
with `a r = 0`. For flat `N` this is `Module.Flat.torsionBy_eq_annihilator_smul_top`. -/
private theorem mem_annihilator_smul_top_of_isZero_Tor_one {r : A} {N : Type u} [AddCommGroup N]
    [Module A N] (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ Ideal.span {r}))).obj
      (.of A N))) {y : N} (hy : r • y = 0) :
    y ∈ (Ideal.span {r}).annihilator • (⊤ : Submodule A N) := by
  let g : Unit → Ideal.span {r} := fun _ ↦ ⟨r, Ideal.mem_span_singleton_self r⟩
  have hg : Submodule.span A (Set.range g) = ⊤ := by
    rw [Set.range_const, Submodule.span_singleton_eq_top_iff]
    rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact ⟨b, rfl⟩
  have hinj : Function.Injective ((Ideal.span {r}).subtype.rTensor N) :=
    (Ideal.span {r}).shortExact_quotientShortComplex.rTensor_injective_of_isZero_Tor_one
      (.of A N) h
  have h0 : g () ⊗ₜ[A] y = 0 := hinj <| by
    rw [map_zero, LinearMap.rTensor_tmul, Submodule.subtype_apply, ← mul_one (g () : A),
      ← smul_eq_mul, TensorProduct.smul_tmul, hy, TensorProduct.tmul_zero]
  obtain ⟨κ, a, z, hz, ha⟩ := TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero A hg
    (n := fun _ ↦ y) (by rw [Fintype.sum_unique]; exact h0)
  rw [show y = ∑ j, a () j • z j from hz ()]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Submodule.mem_annihilator_span_singleton]
  simpa [g] using congrArg Subtype.val (ha j)

/-- Let `H` be the `r`-adic completion of a module `M`. If `Tor₁(A ⧸ r, H) = 0`, then `r` acts
bijectively on the quotient of `H` by the image of `M`. -/
private theorem bijective_smul_quotient_range_of {r : A} {M : Type u} [AddCommGroup M] [Module A M]
    (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ Ideal.span {r}))).obj
      (.of A (AdicCompletion (Ideal.span {r}) M)))) :
    Function.Bijective fun c : AdicCompletion (Ideal.span {r}) M ⧸
      LinearMap.range (AdicCompletion.of (Ideal.span {r}) M) ↦ r • c := by
  set ι := AdicCompletion.of (Ideal.span {r}) M
  have hsurj := AdicCompletion.exists_eq_of_add_smul (M := M) (r := r)
  refine ⟨(injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ r)).mpr fun c hc ↦ ?_,
    fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    -- `r x = ι m` forces `m = r m'`, so `y = x - ι m'` is killed by `r`.
    have hm' := AdicCompletion.comap_of_smul_top_le (Submodule.fg_span_singleton r) M
      (x := m) (by
        rw [Submodule.mem_comap, Submodule.ideal_span_singleton_smul]
        exact ⟨x, trivial, hm.symm⟩)
    rw [Submodule.ideal_span_singleton_smul] at hm'
    obtain ⟨m', -, rfl⟩ := hm'
    have hy : r • (x - ι m') = 0 := by
      rw [smul_sub, ← map_smul]
      exact sub_eq_zero.mpr hm.symm
    -- `y` is a combination of elements `a • z` with `a r = 0`, and `a H = a M` as `H = M + r H`.
    have hmem : x - ι m' ∈ LinearMap.range ι := by
      refine Submodule.smul_le.mpr (fun a ha z _ ↦ ?_)
        (mem_annihilator_smul_top_of_isZero_Tor_one h hy)
      obtain ⟨m₁, w, rfl⟩ := hsurj z
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at ha
      exact ⟨a • m₁, by rw [smul_add, smul_smul, ha, zero_smul, add_zero, map_smul]⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    simpa using add_mem hmem (LinearMap.mem_range_self ι m')
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨m, w, rfl⟩ := hsurj x
    refine ⟨Submodule.Quotient.mk w, (Submodule.Quotient.eq _).mpr ⟨-m, ?_⟩⟩
    rw [map_neg]
    abel

/-- **Flat reductions imply complete flatness**, for a principal ideal. Let `A` have bounded
`r`-power torsion, and let `M` be an `r`-adically separated module such that `M ⧸ r ^ n M` is flat
over `A ⧸ r ^ n` for all `n ≥ 1`. Then `M` is `r`-completely flat. For `r = p` and `M` complete with
bounded `p`-power torsion, this is Lemma 4.7(2) of Bhatt, Morrow and Scholze, *Topological
Hochschild homology and integral `p`-adic Hodge theory*. -/
theorem isCompletelyFlatModule_of_isHausdorff {r : A} {M : ModuleCat.{u} A}
    (hA : ∃ k : ℕ, ∀ (a : A) (n : ℕ), r ^ n * a = 0 → r ^ k * a = 0)
    [IsHausdorff (Ideal.span {r}) M]
    (hflat : ∀ n, 0 < n →
      Flat (A ⧸ Ideal.span {r ^ n}) ((A ⧸ Ideal.span {r ^ n}) ⊗[A] M)) :
    IsCompletelyFlatModule A (Ideal.span {r}) M := by
  have hr : (Ideal.span {r}).FG := Submodule.fg_span_singleton r
  have hM (n : ℕ) (hn : 0 < n) :
      Flat (A ⧸ Ideal.span {r} ^ n) ((A ⧸ Ideal.span {r} ^ n) ⊗[A] M) := by
    rw [Ideal.span_singleton_pow]
    exact hflat n hn
  let H := AdicCompletion (Ideal.span {r}) M
  have : IsAdicComplete (Ideal.span {r}) H := AdicCompletion.isAdicComplete hr
  -- The completion `H` has the same reductions as `M`, so it is completely flat.
  have hH : IsCompletelyFlatModule A (Ideal.span {r}) (.of A H) := by
    refine isCompletelyFlatModule_of_isAdicComplete hA fun n hn ↦ ?_
    have := hM n hn
    exact .of_linearEquiv (((quotTensorEquivQuotSMul H _).trans
      (AdicCompletion.evalQuotientEquiv hr M n)).trans
        (quotTensorEquivQuotSMul M _).symm
          |>.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  -- Compare `M` with `H` through `0 → M → H → H ⧸ M → 0`.
  let ι := AdicCompletion.of (Ideal.span {r}) M
  have hC := bijective_smul_quotient_range_of (hH.isZero_Tor_of_isTorsionBySet
    ((Ideal.span {r}).isTorsionBySet_of_isScalarTower (A ⧸ Ideal.span {r})) one_pos)
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero ι (LinearMap.range ι).mkQ (LinearMap.range_mkQ_comp ι))
    (LinearMap.exact_map_mkQ_range ι) (AdicCompletion.of_injective _ M)
    (Submodule.mkQ_surjective _)
  refine isCompletelyFlatModule_iff.mpr ⟨fun n hn ↦ ?_, pow_one (Ideal.span {r}) ▸ hM 1 one_pos⟩
  exact hS.isZero_Tor_X₁ _ (isZero_Tor_succ_of_bijective_smul hC n)
    ((isCompletelyFlatModule_iff.mp hH).1 n hn)

end TauCeti.DerivedDeRham
