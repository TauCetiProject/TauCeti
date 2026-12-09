/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Ring.Commute
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# Décalage of Koszul complexes

Let `M` be a module over a commutative ring `R` on which multiplication by `f ∈ R` is injective,
and `D : ι → Module.End R M` a pairwise commuting family. This file computes the principal
décalage `E_f(K_M(D))` of the Koszul complex `K_M(D)` (`TauCeti.koszulCochainComplex`) in the two
cases of Bhatt–Morrow–Scholze, Lemma 7.9, which drive the local computation of `Lη_μ` on
Koszul complexes of the operators `γᵢ - 1` of a torus.

* If some member of the family divides `f`, that is `E * D i = f • 1` for an endomorphism `E`
  commuting with the family, then `f` annihilates the cohomology of `K_M(D)`, and `E_f(K_M(D))`
  is acyclic (`TauCeti.exactAt_principalDecalage_koszulCochainComplex`). For scalars
  `D j = g j • 1` the hypothesis is that `g i` divides `f`
  (`TauCeti.exactAt_principalDecalage_koszulCochainComplex_smul_one`).
* If `f` divides every member of the family, `D = f • D'`, then the Koszul differential of `D` is
  `f` times that of `D'`, so every cochain lies in the divisibility submodule and the divided
  differential is the Koszul differential of `D'`: `E_f(K_M(f • D')) ≅ K_M(D')`
  (`TauCeti.principalDecalageKoszulCochainComplexIso`). For scalars this is
  `E_f(K_M(f h₁, …, f h_d)) ≅ K_M(h₁, …, h_d)`
  (`TauCeti.principalDecalageKoszulCochainComplexSMulOneIso`).

In the normalized model `E_f` the second isomorphism is the identity on cochains; under the
identification of `E_f` with `η_f ⊆ K_M(D)[1/f]` it is multiplication by `fⁿ` in degree `n`.
For instance, for the scalars `f²` and `f³` on `M = R`, décalage along `f` gives the Koszul
complex of `f` and `f²`.

## Main results

* `TauCeti.exactAt_principalDecalage_koszulCochainComplex`: `E_f(K_M(D))` is acyclic when some
  `D i` divides `f`.
* `TauCeti.exactAt_principalDecalage_koszulCochainComplex_smul_one`: the scalar case.
* `TauCeti.decalageSubmodule_koszulCochainComplex_eq_top`: if `D = f • D'`, every cochain of
  `K_M(D)` has differential divisible by `f`.
* `TauCeti.principalDecalageKoszulCochainComplexIso`: `E_f(K_M(D)) ≅ K_M(D')` if `D = f • D'`.
* `TauCeti.principalDecalageKoszulCochainComplexSMulOneIso`: the scalar case.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), arXiv:1602.03148, Lemma 7.9.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

variable {R : Type u} [CommRing R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] {f : R} (hM : IsSMulRegular M f)

variable (D : ι → Module.End R M) (hD : Pairwise fun i j ↦ Commute (D i) (D j))

section Acyclic

/-- **Décalage kills the Koszul complex of a family with a divisor of `f`** (BMS1, Lemma 7.9(i)).
If `E * D i = f • 1` for an endomorphism `E` commuting with every `D j`, then the principal
décalage `E_f(K_M(D))` is acyclic. -/
theorem exactAt_principalDecalage_koszulCochainComplex (i : ι) (E : Module.End R M)
    (hE : ∀ j, Commute (D j) E) (hEf : E * D i = f • 1) (n : ℤ) :
    ((koszulCochainComplex D hD).principalDecalage f
      (isSMulRegular_koszulCochainComplex_X D hD hM)).ExactAt n :=
  (CochainComplex.exactAt_principalDecalage_iff _).2 fun x ↦
    smul_homology_koszulCochainComplex_eq_zero D hD i E hE hEf x

/-- **Décalage kills a Koszul complex of scalars one of which divides `f`** (BMS1, Lemma 7.9(i)).
If `g i` divides `f`, then the principal décalage `E_f(K_M(g))` is acyclic. -/
theorem exactAt_principalDecalage_koszulCochainComplex_smul_one {g : ι → R} {i : ι}
    (hi : g i ∣ f) (n : ℤ) :
    ((koszulCochainComplex (fun j ↦ g j • (1 : Module.End R M))
      (pairwise_commute_smul_one g)).principalDecalage f
        (isSMulRegular_koszulCochainComplex_X _ _ hM)).ExactAt n := by
  obtain ⟨c, rfl⟩ := hi
  exact exactAt_principalDecalage_koszulCochainComplex hM (fun j ↦ g j • 1) _ i (c • 1)
    (fun _ ↦ (Commute.one_right _).smul_right _) (by rw [smul_mul_smul_comm, one_mul, mul_comm]) n

end Acyclic

section Divisible

variable {D} (D' : ι → Module.End R M) (hDD' : ∀ j, D j = f • D' j)
include hDD'

/-- If `f` divides every member of the family, `D = f • D'`, then every Koszul cochain has
differential divisible by `f`. -/
theorem decalageSubmodule_koszulCochainComplex_eq_top (n : ℤ) :
    (koszulCochainComplex D hD).decalageSubmodule f n = ⊤ := by
  obtain rfl : D = f • D' := funext hDD'
  refine eq_top_iff.2 fun ω _ ↦ CochainComplex.mem_decalageSubmodule_of_smul_eq
    (y := ⟨koszulCochainDifferential D' ω.val,
      koszulCochainDifferential_mem_koszulCochainsInt D' ω.property⟩) (Subtype.ext ?_)
  rw [koszulCochainComplex_d_apply _ hD rfl, koszulCochainDifferential_smul,
    LinearMap.smul_apply]
  exact (koszulCochainComplex_X_smul_val _ hD f _).symm

variable (hD' : Pairwise fun i j ↦ Commute (D' i) (D' j))

/-- **The décalage of a Koszul complex divisible by `f`** (BMS1, Lemma 7.9(ii)). If
`D j = f • D' j` for every `j`, the principal décalage `E_f(K_M(D))` is the Koszul complex
`K_M(D')`: every cochain lies in `E_f(K_M(D))`, and the divided differential is the Koszul
differential of `D'`. -/
noncomputable def principalDecalageKoszulCochainComplexIso :
    (koszulCochainComplex D hD).principalDecalage f
        (isSMulRegular_koszulCochainComplex_X D hD hM) ≅ koszulCochainComplex D' hD' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofTop _
      (decalageSubmodule_koszulCochainComplex_eq_top hD D' hDD' n)).toModuleIso)
    (by
      rintro n _ rfl
      ext ω
      refine isSMulRegular_koszulCochainComplex_X D' hD' hM (n + 1) (Subtype.ext ?_)
      obtain rfl : D = f • D' := funext hDD'
      have h := congrArg Subtype.val (CochainComplex.smul_principalDecalage_d
        (isSMulRegular_koszulCochainComplex_X _ hD hM) n (n + 1) ω)
      rw [koszulCochainComplex_d_apply _ hD rfl, koszulCochainDifferential_smul] at h
      -- The terms of `K_M(f • D')` and `K_M(D')` are the same submodule
      -- (`koszulCochainComplex_X`), so `ω.val` is also a cochain of `K_M(D')`.
      exact (congrArg (f • ·) (koszulCochainComplex_d_apply D' hD' rfl
        (show (koszulCochainComplex D' hD').X n from ω.val))).trans h.symm)

/-- `principalDecalageKoszulCochainComplexIso` does not change the underlying cochain. -/
@[simp]
theorem principalDecalageKoszulCochainComplexIso_hom_f_apply (n : ℤ)
    (ω : (koszulCochainComplex D hD).decalageSubmodule f n) :
    Subtype.val (((principalDecalageKoszulCochainComplexIso hM hD D' hDD' hD').hom.f n) ω) =
      Subtype.val ω.val :=
  (rfl)

/-- The inverse of `principalDecalageKoszulCochainComplexIso` does not change the underlying
cochain. -/
@[simp]
theorem principalDecalageKoszulCochainComplexIso_inv_f_apply (n : ℤ)
    (ω : koszulCochainsInt R ι M n) :
    Subtype.val (Subtype.val
      (((principalDecalageKoszulCochainComplexIso hM hD D' hDD' hD').inv.f n) ω)) =
      Subtype.val ω :=
  (rfl)

end Divisible

/-- **The décalage of a Koszul complex of scalars divisible by `f`** (BMS1, Lemma 7.9(ii)): the
principal décalage `E_f(K_M(f h₁, …, f h_d))` is the Koszul complex `K_M(h₁, …, h_d)`. -/
noncomputable def principalDecalageKoszulCochainComplexSMulOneIso (h : ι → R) :
    (koszulCochainComplex (fun j ↦ (f * h j) • (1 : Module.End R M))
      (pairwise_commute_smul_one _)).principalDecalage f
        (isSMulRegular_koszulCochainComplex_X _ _ hM) ≅
      koszulCochainComplex (fun j ↦ h j • (1 : Module.End R M)) (pairwise_commute_smul_one h) :=
  principalDecalageKoszulCochainComplexIso hM _ _ (fun j ↦ by rw [mul_smul]) _

/-- `principalDecalageKoszulCochainComplexSMulOneIso` does not change the underlying cochain. -/
@[simp]
theorem principalDecalageKoszulCochainComplexSMulOneIso_hom_f_apply (h : ι → R) (n : ℤ)
    (ω : (koszulCochainComplex (fun j ↦ (f * h j) • (1 : Module.End R M))
      (pairwise_commute_smul_one _)).decalageSubmodule f n) :
    Subtype.val (((principalDecalageKoszulCochainComplexSMulOneIso hM h).hom.f n) ω) =
      Subtype.val ω.val :=
  (rfl)

/-- The inverse of `principalDecalageKoszulCochainComplexSMulOneIso` does not change the
underlying cochain. -/
@[simp]
theorem principalDecalageKoszulCochainComplexSMulOneIso_inv_f_apply (h : ι → R) (n : ℤ)
    (ω : koszulCochainsInt R ι M n) :
    Subtype.val (Subtype.val
      (((principalDecalageKoszulCochainComplexSMulOneIso hM h).inv.f n) ω)) =
      Subtype.val ω :=
  (rfl)

end TauCeti
