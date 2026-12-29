/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FormalGroup.LubinTate.SemilinearIso
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Lubin–Tate characters of different uniformizers

Let `O` be a complete discrete valuation ring with finite residue field of cardinality `q`, and let
`π` and `ϖ = v π` be two uniformizers, with `v` a unit. This file compares the Lubin–Tate characters
`χ_π` and `χ_ϖ` on an automorphism `σ` which restricts to a lift of Frobenius on a large unramified
extension: there `χ_ϖ(σ) = v χ_π(σ)`.

More precisely, let `A` be a complete discrete valuation ring over `O` in which `π` is a
uniformizer, let `φ` be an `O`-algebra endomorphism of `A` lifting the `q`-power Frobenius of the
residue field, and let `σ` be an automorphism of a domain over `A` which acts on `A` as `φ`. Suppose
that `φ(w) = v w` for a unit `w` of `A`. By
`TauCeti.IsLubinTateSeries.exists_formalGroupIso_map_eq_subst_act` there is an isomorphism
`θ : F_f ≅ F_g` of Lubin–Tate modules over `A` with `θ^φ = θ ∘ [v]_f`. It carries torsion points to
torsion points of the same exact level, and on a torsion point `t` of `F_f`, with `c = χ_π(σ)`,

`σ(θ(t)) = θ^φ(σ(t)) = θ([v]_f([c]_f(t))) = [v c]_g(θ(t))`.

## Main results

* `TauCeti.IsLubinTatePolynomial.character_eq_mul_character`: `χ_ϖ(σ) = v χ_π(σ)`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §2, Lemma 2 and the proof of Theorem 3.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.7.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti.IsLubinTatePolynomial

/-- Let `P` be a Lubin–Tate polynomial and `Q` a polynomial over `A`, let `φ` be an endomorphism of
`A` fixing their coefficients, and let `θ` be a series with `θ(0) = 0` and invertible linear
coefficient such that `Q(θ) = θ^φ(P)`. Then a torsion point `t` for `P` is a root of the `k`-th
iterate of `P` exactly when `θ(t)` is a root of the `k`-th iterate of `Q`. -/
private theorem aeval_aevalRoot_iterate_eq_zero_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [CommRing B] [Algebra A B] {φ : A →+* A} {c : A} {q : ℕ}
    {P Q : A[X]} (hP : IsLubinTatePolynomial c q P) (hPφ : P.map φ = P) (hQφ : Q.map φ = Q)
    (k : ℕ) {θ : PowerSeries A}
    (hθ₀ : PowerSeries.constantCoeff θ = 0) (hθ₁ : IsUnit (PowerSeries.coeff 1 θ))
    (hθ : (Q : PowerSeries A).subst θ = (θ.map φ).subst (P : PowerSeries A)) {m : ℕ} {t : B}
    (ht : aeval t (P.comp^[m] X) = 0) :
    aeval ((hP.isDistinguishedAt_iterate m).aevalRoot ht θ) (Q.comp^[k] X) = 0 ↔
      aeval t (P.comp^[k] X) = 0 := by
  induction k generalizing θ t with
  | zero =>
    simpa using ((hP.isDistinguishedAt_iterate m).associated_aevalRoot ht hθ₀ hθ₁).eq_zero_iff.symm
  | succ k ih =>
    have H := hP.isDistinguishedAt_iterate m
    have hP₀ := hP.isLubinTateSeries.hasSubst
    have hsucc (R : A[X]) (s : B) (j : ℕ) :
        aeval s (R.comp^[j + 1] X) = aeval (aeval s R) (R.comp^[j] X) := by
      rw [Function.iterate_succ_apply, comp_X, aeval_iterate_comp]
    have hφθ₀ : PowerSeries.constantCoeff (θ.map φ) = 0 := by
      rw [PowerSeries.constantCoeff_map, hθ₀, map_zero]
    -- `Q(θ(t)) = θ^φ(P(t))`, and `θ^φ` satisfies the same hypotheses as `θ`
    have ht' : aeval (H.aevalRoot ht (P : PowerSeries A)) (P.comp^[m] X) = 0 := by
      rw [H.aevalRoot_coe, ← hsucc]
      exact hP.aeval_iterate_eq_zero_of_le m.le_succ ht
    rw [hsucc, hsucc,
      H.aeval_aevalRoot ht Q (.of_constantCoeff_zero' hθ₀), hθ, H.aevalRoot_subst ht H hP₀ ht',
      ih (θ := θ.map φ) hφθ₀
        (by simpa using hθ₁.map φ) ?_ ht', H.aevalRoot_coe]
    have h := congrArg (PowerSeries.map φ) hθ
    -- `PowerSeries.map` is `MvPowerSeries.map` on the unit index type.
    have hl : (PowerSeries.map φ) ((Q : PowerSeries A).subst θ) =
        ((Q : PowerSeries A).map φ).subst (θ.map φ) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hθ₀) _
    have hr : (PowerSeries.map φ) ((θ.map φ).subst (P : PowerSeries A)) =
        ((θ.map φ).map φ).subst ((P : PowerSeries A).map φ) :=
      PowerSeries.map_subst hP₀ _
    rwa [hl, hr, ← polynomial_map_coe, ← polynomial_map_coe, hPφ, hQφ] at h

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A]
  [Algebra O A] {π ϖ : O} {f g : O[X]}

/-- If `θ : F_f → F_g` is a homomorphism of formal `O`-modules over `A` with `θ^φ = θ ∘ [v]_f`, then
`θ^φ ∘ [b]_f = [v b]_g ∘ θ`. -/
private theorem map_subst_act_eq (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) (f : PowerSeries O))
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) (g : PowerSeries O))
    {θ : FormalGroupHom ((hf.formalGroup hπ).map (algebraMap O A))
      ((hg.formalGroup hϖ).map (algebraMap O A))}
    (hθ : ∀ a : O, θ.comp (((hf.formalModule hπ).act a).map (algebraMap O A)) =
      (((hg.formalModule hϖ).act a).map (algebraMap O A)).comp θ) {φ : A →+* A} {v : O}
    (hθφ : θ.toPowerSeries.map φ = θ.toPowerSeries.subst
      (((hf.formalModule hπ).act v).toPowerSeries.map (algebraMap O A))) (b : O) :
    (θ.toPowerSeries.map φ).subst
        (((hf.formalModule hπ).act b).toPowerSeries.map (algebraMap O A)) =
      (((hg.formalModule hϖ).act (v * b)).toPowerSeries.map (algebraMap O A)).subst
        θ.toPowerSeries := by
  simp only [hθφ, ← FormalGroupHom.map_toPowerSeries, ← FormalGroupHom.comp_toPowerSeries]
  rw [FormalGroupHom.comp_assoc, ← FormalGroupHom.map_comp, ← FormalModule.act_mul, hθ]

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] {B K : Type*} [CommRing B] [IsDomain B] [Algebra O B]
  [Algebra A B] [IsScalarTower O A B] [FaithfulSMul O B] [CommRing K] [Algebra O K] [Algebra K B]
  [IsScalarTower O K B]

/-- An automorphism `σ` which acts on `A` as `φ` sends the image `θ(t)` of a torsion point `t` of
`F_f` to `[v c]_g(θ(t))`, where `c = χ_π(σ)`, provided that `θ^φ ∘ [c]_f = [v c]_g ∘ θ`. -/
private theorem apply_aevalRoot_eq [IsLocalHom (algebraMap O A)] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hL : ∀ m, ((f.comp^[m] X).map (algebraMap O B)).Splits) (hϖ : Irreducible ϖ)
    (hg : IsLubinTatePolynomial ϖ (Nat.card (ResidueField O)) g) {φ : A →+* A} {σ : Gal(B/K)}
    (hσ : ∀ x, σ (algebraMap A B x) = algebraMap A B (φ x)) {θ : PowerSeries A}
    (hθ₀ : PowerSeries.constantCoeff θ = 0) {v : O}
    (hθ : (θ.map φ).subst (((hf.isLubinTateSeries.formalModule hπ).act
        (character K hπ hf hL σ : O)).toPowerSeries.map (algebraMap O A)) =
      (((hg.isLubinTateSeries.formalModule hϖ).act
        (v * character K hπ hf hL σ)).toPowerSeries.map (algebraMap O A)).subst θ) {m : ℕ} {t : B}
    (ht : aeval t (f.comp^[m] X) = 0)
    (htA : aeval t ((f.map (algebraMap O A)).comp^[m] X) = 0)
    (hs : aeval (((hf.map (algebraMap O A) rfl).isDistinguishedAt_iterate m).aevalRoot htA θ)
      (g.comp^[m] X) = 0) :
    σ (((hf.map (algebraMap O A) rfl).isDistinguishedAt_iterate m).aevalRoot htA θ) =
      (hg.isDistinguishedAt_iterate m).aevalRoot hs
        ((hg.isLubinTateSeries.formalModule hϖ).act
          (v * character K hπ hf hL σ)).toPowerSeries := by
  have H := (hf.map (algebraMap O A) rfl).isDistinguishedAt_iterate m
  have H' := (hg.map (algebraMap O A) rfl).isDistinguishedAt_iterate m
  -- `σ(t) = [c]_f(t)`, computed over `A`
  have hσt := ((hf.isDistinguishedAt_iterate _).aevalRoot_map_algebraMap ht H htA _).trans
    (apply_eq_aevalRoot_character hπ hf hL σ ht).symm
  have hσtA : aeval (σ t) ((f.map (algebraMap O A)).comp^[m] X) = 0 :=
    (aeval_iterate_comp_map_algebraMap (S := A) f _ _).trans <|
      (aeval_algHom_apply (σ.toAlgHom.restrictScalars O) t _).trans (by rw [ht, map_zero])
  have hc := (((hf.isLubinTateSeries.formalModule hπ).act
    (character K hπ hf hL σ : O)).map (algebraMap O A)).hasSubst
  rw [FormalGroupHom.map_toPowerSeries] at hc
  have hsA := (aeval_iterate_comp_map_algebraMap (S := A) g _ _).trans hs
  calc σ (H.aevalRoot htA θ) = H.aevalRoot hσtA (θ.map φ) :=
        H.map_aevalRoot_of_comp_eq htA (σ := (σ : B →+* B)) (RingHom.ext hσ) H hσtA _
    _ = H.aevalRoot htA ((θ.map φ).subst (((hf.isLubinTateSeries.formalModule hπ).act
          (character K hπ hf hL σ : O)).toPowerSeries.map (algebraMap O A))) := by
        rw [H.aevalRoot_subst htA H hc (by rwa [hσt])]
        exact H.aevalRoot_congr _ H _ hσt.symm _
    _ = H'.aevalRoot hsA (((hg.isLubinTateSeries.formalModule hϖ).act
          (v * character K hπ hf hL σ)).toPowerSeries.map (algebraMap O A)) := by
        rw [hθ, H.aevalRoot_subst htA H' (.of_constantCoeff_zero' hθ₀) hsA]
    _ = _ := (hg.isDistinguishedAt_iterate _).aevalRoot_map_algebraMap hs _ hsA _

/-- **Lubin–Tate characters of different uniformizers on a lift of Frobenius.** Let `π` and
`ϖ = v π` be uniformizers of `O`, with `v` a unit. Let `A` be a complete discrete valuation ring
over `O` in which `π` is a uniformizer, let `φ` be an `O`-algebra endomorphism of `A` lifting the
`q`-power Frobenius of the residue field, where `q` is the residue cardinality of `O`, and let `w`
be a unit of `A` with `φ(w) = v w`. If an automorphism `σ` of a domain `B` over `A` acts on the
image of `A` as `φ`, then `χ_ϖ(σ) = v χ_π(σ)`. -/
theorem character_eq_mul_character (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hL : ∀ m, ((f.comp^[m] X).map (algebraMap O B)).Splits) (hϖ : Irreducible ϖ)
    (hg : IsLubinTatePolynomial ϖ (Nat.card (ResidueField O)) g)
    (hL' : ∀ m, ((g.comp^[m] X).map (algebraMap O B)).Splits)
    (hA : Irreducible (algebraMap O A π)) {φ : A →ₐ[O] A}
    (hφ : ∀ x, residue A (φ x) = residue A x ^ Nat.card (ResidueField O)) {v : Oˣ}
    (hv : ϖ = v * π) {w : Aˣ} (hw : φ w = algebraMap O A v * w) {σ : Gal(B/K)}
    (hσ : ∀ x, σ (algebraMap A B x) = algebraMap A B (φ x)) :
    character K hϖ hg hL' σ = v * character K hπ hf hL σ := by
  have : IsLocalHom (algebraMap O A) :=
    TauCeti.IsDiscreteValuationRing.isLocalHom_of_not_isUnit_map _ hπ hA.not_isUnit
  obtain ⟨θ, hθa, hθ₁, hθφ⟩ := hf.isLubinTateSeries.exists_formalGroupIso_map_eq_subst_act
    hg.isLubinTateSeries hπ hϖ hA hφ hv hw
  have hθ₀ := θ.toHom.zero_constantCoeff
  have hkey := map_subst_act_eq hπ hϖ hf.isLubinTateSeries hg.isLubinTateSeries hθa hθφ
  have hθfg : ((g.map (algebraMap O A) : A[X]) : PowerSeries A).subst θ.toHom.toPowerSeries =
      (θ.toHom.toPowerSeries.map (φ : A →+* A)).subst
        ((f.map (algebraMap O A) : A[X]) : PowerSeries A) := by
    have h := hkey π
    rw [← hv, IsLubinTateSeries.formalModule_act_uniformizer,
      IsLubinTateSeries.formalModule_act_uniformizer] at h
    simpa only [polynomial_map_coe] using h.symm
  have hfix (h : O[X]) : (h.map (algebraMap O A)).map (φ : A →+* A) = h.map (algebraMap O A) := by
    ext
    simp
  rw [Units.ext_iff, Units.val_mul]
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr fun m ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right m.le_succ ?_
  -- `t` is a torsion point of `F_f` of exact level `m + 1`, and `θ(t)` is one of `F_g`
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero hπ hf (hL (m + 1))
  have htA := (aeval_iterate_comp_map_algebraMap (S := A) f (m + 1) t).trans ht
  have hlevel (k : ℕ) := aeval_aevalRoot_iterate_eq_zero_iff (hf.map (algebraMap O A) rfl)
    (hfix f) (hfix g) k hθ₀ (hθ₁ ▸ w.isUnit) hθfg htA
  simp only [aeval_iterate_comp_map_algebraMap] at hlevel
  have hs := (hlevel _).mpr ht
  exact (character_sub_mem_iff hϖ hg hL' σ hs ((hlevel m).not.mpr ht') _).mpr <|
    apply_aevalRoot_eq hπ hf hL hϖ hg hσ hθ₀ (hkey _) ht htA hs

end TauCeti.IsLubinTatePolynomial
