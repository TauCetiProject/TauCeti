/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Flat.CompletelyFlat
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.QuotientIdeal
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat.Completion
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Flat.Kernel
import TauCeti.RingTheory.AdicCompletion.Orthonormalizable
import TauCeti.RingTheory.Flat.CompletelyFlat.Torsion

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
* `TauCeti.DerivedDeRham.isCompletelyFlatModule_of_forall_adicCompletion_finsupp`: the general
  argument for complete `M`, for any finitely generated `K` such that the completed free modules are
  `K`-completely flat.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral `p`-adic
  Hodge theory*, Publ. Math. IHÉS 129 (2019), Lemma 4.7.
* A. Yekutieli, *Flatness and completion revisited*, arXiv:1606.01832v3, Theorem 5.9, for weakly
  proregular ideals.

Adapted from LogPrismatic (https://github.com/NicolasDiaz-WahlMath/LogPrismatic, Apache 2.0) by the
same authors.
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct

universe u

namespace TauCeti.DerivedDeRham

open _root_.Module

variable {A : Type u} [CommRing A] {K : Ideal A}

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
    obtain ⟨π, hπ⟩ := AdicCompletion.exists_surjective_of_isAdicComplete K M
    have := LinearMap.isAdicComplete_ker (u := π) hK
    refine ModuleCat.isZero_Tor_one_quotient_of_ker_inf_le hπ ?_
      ((isCompletelyFlatModule_iff.mp (hfree M)).1 1 one_pos)
    simpa using (LinearMap.ker_inf_pow_smul_top_eq (K := K) hπ 1).le
  | succ n ih =>
    obtain ⟨π, hπ⟩ := AdicCompletion.exists_surjective_of_isAdicComplete K M
    have := LinearMap.isAdicComplete_ker (u := π) hK
    have (m : ℕ) := LinearMap.flat_quotient_pow_smul_top_ker (K := K) hπ m
    exact (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
      (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π))
      (LinearMap.exact_subtype_ker_map π) (Submodule.subtype_injective _) hπ).isZero_Tor_succ_X₃ _
        ((isCompletelyFlatModule_iff.mp (hfree M)).1 (n + 2) n.succ.succ_pos) (ih _)

/-- **Flat reductions imply complete flatness**, if the completed free modules are completely flat.
Let `K` be a finitely generated ideal of `A` such that the `K`-adic completion of every free module
is `K`-completely flat, and let `M` be a `K`-adically complete module whose reductions modulo
`K ^ n` are flat for all `n ≥ 1`. Then `M` is `K`-completely flat. -/
theorem isCompletelyFlatModule_of_forall_adicCompletion_finsupp (hK : K.FG)
    (hfree : ∀ X : Type u, IsCompletelyFlatModule A K (.of A (AdicCompletion K (X →₀ A))))
    {M : ModuleCat.{u} A} [IsAdicComplete K M]
    (hflat : ∀ n, 0 < n → Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] M)) :
    IsCompletelyFlatModule A K M := by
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
  exact isZero_Tor_succ_of_isAdicComplete hK hfree n M

/-- **Flat reductions imply complete flatness**, for the ideal `(r) + I`. Let `I` be a finitely
generated projective ideal of `A` such that `r ^ k` kills the `r`-power torsion of `A ⧸ I`, for
instance `r = p` for a bounded prism `(A, I)`. Let `M` be an `(r, I)`-adically complete module whose
reductions modulo `((r) + I) ^ n` are flat for all `n ≥ 1`. Then `M` is `(r, I)`-completely flat. -/
theorem isCompletelyFlatModule_sup_of_isAdicComplete {I : Ideal A} {r : A} {k : ℕ}
    [Module.Finite A I] [Module.Projective A I] {M : ModuleCat.{u} A}
    (hk : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) [IsAdicComplete (Ideal.span {r} ⊔ I) M]
    (hflat : ∀ n, 0 < n → Flat (A ⧸ (Ideal.span {r} ⊔ I) ^ n)
      ((A ⧸ (Ideal.span {r} ⊔ I) ^ n) ⊗[A] M)) :
    IsCompletelyFlatModule A (Ideal.span {r} ⊔ I) M :=
  isCompletelyFlatModule_of_forall_adicCompletion_finsupp
    ((Submodule.fg_span_singleton r).sup (Module.Finite.iff_fg.1 inferInstance))
    (fun X ↦ (isCompletelyFlatModule_of_flat (.of A (X →₀ A))).adicCompletion hk) hflat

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
  have hC := AdicCompletion.bijective_smul_quotient_range_of
    (ModuleCat.torsionBy_le_annihilator_smul_top_of_isZero_Tor_one (hH.isZero_Tor_of_isTorsionBySet
      ((Ideal.span {r}).isTorsionBySet_of_isScalarTower (A ⧸ Ideal.span {r})) one_pos))
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero ι (LinearMap.range ι).mkQ (LinearMap.range_mkQ_comp ι))
    (LinearMap.exact_map_mkQ_range ι) (AdicCompletion.of_injective _ M)
    (Submodule.mkQ_surjective _)
  refine isCompletelyFlatModule_iff.mpr ⟨fun n hn ↦ ?_, pow_one (Ideal.span {r}) ▸ hM 1 one_pos⟩
  exact hS.isZero_Tor_X₁ _ (ModuleCat.isZero_Tor_quotient_of_bijective_smul hC (n + 1))
    ((isCompletelyFlatModule_iff.mp hH).1 n hn)

end TauCeti.DerivedDeRham
