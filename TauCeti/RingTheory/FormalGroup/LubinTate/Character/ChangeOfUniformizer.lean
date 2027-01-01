/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
import TauCeti.RingTheory.FormalGroup.LubinTate.SemilinearIso

/-!
# Lubin–Tate characters of different uniformizers

Let `O` be a complete discrete valuation ring with finite residue field of cardinality `q`, and let
`π` and `ϖ = v π` be two uniformizers, with `v` a unit. This file compares the Lubin–Tate characters
`χ_π` and `χ_ϖ` on automorphisms `σ` which act on a large unramified extension. If `σ` restricts to
a lift `φ` of Frobenius there, and `φ(w) = v w` for some unit `w`, then `χ_ϖ(σ) = v χ_π(σ)`.

More precisely, let `A` be a complete discrete valuation ring over `O` in which `π` is a
uniformizer, let `φ` be an `O`-algebra endomorphism of `A` lifting the `q`-power Frobenius of the
residue field, and suppose that `φ(w) = v w` for a unit `w` of `A`. Let `f` and `g` be Lubin–Tate
polynomials for `π` and `ϖ`, and let `B` be a domain over `A` which contains `O` faithfully and in
which all iterates of `f` and `g` split, so that both characters are defined on automorphisms of
`B`. Let `σ` be such an automorphism which acts on `A` as an endomorphism `ψ` with `ψ(w) = c w` for
a unit `c` of `O`; for example `ψ = φ` and `c = v`, or `ψ = id` and `c = 1`. By
`TauCeti.IsLubinTateSeries.exists_formalModuleHom_map_eq_subst_act` there is an isomorphism
`θ : F_f ≅ F_g` of Lubin–Tate modules over `A` with `θ^ψ = θ ∘ [c]_f`. It carries torsion points to
torsion points of the same exact level
(`TauCeti.IsLubinTatePolynomial.aeval_aevalRoot_iterate_eq_zero_iff`), and on a torsion point `t` of
`F_f`, with `b = χ_π(σ)`,

`σ(θ(t)) = θ^ψ(σ(t)) = θ([c]_f([b]_f(t))) = [c b]_g(θ(t))`.

## Main results

* `TauCeti.IsLubinTatePolynomial.character_eq_mul_character`: `χ_ϖ(σ) = c χ_π(σ)`, for `σ` acting on
  `A` as an `O`-algebra endomorphism `ψ` with `ψ(w) = c w`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §2, Lemma 2 and the proof of Theorem 3.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.7.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti.IsLubinTatePolynomial

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A]
  [Algebra O A] {π ϖ : O} {f g : O[X]}

/-- If `θ : F_f → F_g` is a homomorphism of formal `O`-modules over `A` with `θ^φ = θ ∘ [v]_f`, then
`θ^φ ∘ [b]_f = [v b]_g ∘ θ`. -/
private theorem map_subst_act_eq (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O)) (f : PowerSeries O))
    (hg : IsLubinTateSeries ϖ (Nat.card (ResidueField O)) (g : PowerSeries O))
    (θ : FormalModule.Hom ((hf.formalModule hπ).map (Algebra.ofId O A))
      ((hg.formalModule hϖ).map (Algebra.ofId O A))) {φ : A →+* A} {v : O}
    (hθφ : θ.toPowerSeries.map φ = θ.toPowerSeries.subst
      (((hf.formalModule hπ).act v).toPowerSeries.map (algebraMap O A))) (b : O) :
    (θ.toPowerSeries.map φ).subst
        (((hf.formalModule hπ).act b).toPowerSeries.map (algebraMap O A)) =
      (((hg.formalModule hϖ).act (v * b)).toPowerSeries.map (algebraMap O A)).subst
        θ.toPowerSeries := by
  have h := θ.comp_act_toPowerSeries (v * b)
  have hs (a : O) := (((hf.formalModule hπ).map (Algebra.ofId O A)).act a).hasSubst
  rw [FormalModule.act_mul_toPowerSeries, ← PowerSeries.subst_comp_subst_apply (hs v) (hs b)] at h
  simpa only [hθφ, FormalModule.map_act, FormalGroupHom.map_toPowerSeries,
    Algebra.toRingHom_ofId] using h

variable [IsAdicComplete (maximalIdeal O) O] {B K : Type*} [CommRing B] [IsDomain B] [Algebra O B]
  [Algebra A B] [IsScalarTower O A B] [FaithfulSMul O B] [CommRing K] [Algebra O K] [Algebra K B]
  [IsScalarTower O K B]

/-- An automorphism `σ` which acts on `A` as `φ` sends the image `θ(t)` of a torsion point `t` of
`F_f` to `[v c]_g(θ(t))`, where `c = χ_π(σ)`, provided that `θ(0) = 0`, that `θ(t)` is a torsion
point of `F_g`, and that `θ^φ ∘ [c]_f = [v c]_g ∘ θ`. -/
private theorem apply_aevalRoot_eq [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsLocalHom (algebraMap O A)] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hL : ∀ m, ((f.comp^[m] X).map (algebraMap O B)).Splits) (hϖ : Irreducible ϖ)
    (hg : IsLubinTatePolynomial ϖ (Nat.card (ResidueField O)) g) {φ : A →+* A} {σ : Gal(B/K)}
    (hσ : ∀ x, σ (algebraMap A B x) = algebraMap A B (φ x)) {θ : PowerSeries A}
    (hθ₀ : PowerSeries.constantCoeff θ = 0) {v : O}
    (hθ : (θ.map φ).subst (((hf.isLubinTateSeries.formalModule hπ).act
        (character K hπ hf hL σ : O)).toPowerSeries.map (algebraMap O A)) =
      (((hg.isLubinTateSeries.formalModule hϖ).act
        (v * character K hπ hf hL σ)).toPowerSeries.map (algebraMap O A)).subst θ) {m : ℕ} {t : B}
    (htA : aeval t ((f.map (algebraMap O A)).comp^[m] X) = 0)
    (hs : aeval (((hf.map (algebraMap O A) rfl).isDistinguishedAt_iterate m).aevalRoot htA θ)
      (g.comp^[m] X) = 0) :
    σ (((hf.map (algebraMap O A) rfl).isDistinguishedAt_iterate m).aevalRoot htA θ) =
      (hg.isDistinguishedAt_iterate m).aevalRoot hs
        ((hg.isLubinTateSeries.formalModule hϖ).act
          (v * character K hπ hf hL σ)).toPowerSeries := by
  have ht := (aeval_iterate_comp_map_algebraMap (S := A) f m t).symm.trans htA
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

/-- **Comparison of the Lubin–Tate characters of different uniformizers.** Let `π` and
`ϖ = v π` be uniformizers of `O`, with `v` a unit. Let `A` be a complete discrete valuation ring
over `O` in which `π` is a uniformizer, let `φ` be an `O`-algebra endomorphism of `A` lifting the
`q`-power Frobenius of the residue field, where `q` is the residue cardinality of `O`, and let `w`
be a unit of `A` with `φ(w) = v w`. Let `B` be a domain over `A` which contains `O` faithfully and
in which all iterates of the Lubin–Tate polynomials `f` for `π` and `g` for `ϖ` split. If an
automorphism `σ` of `B` over `K` acts on the image of `A` as an `O`-algebra endomorphism `ψ` with
`ψ(w) = c w` for a unit `c` of `O`, then `χ_ϖ(σ) = c χ_π(σ)`. The case `ψ = φ` and
`c = v` is that of a lift of Frobenius. -/
theorem character_eq_mul_character [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hL : ∀ m, ((f.comp^[m] X).map (algebraMap O B)).Splits) (hϖ : Irreducible ϖ)
    (hg : IsLubinTatePolynomial ϖ (Nat.card (ResidueField O)) g)
    (hL' : ∀ m, ((g.comp^[m] X).map (algebraMap O B)).Splits)
    (hA : Irreducible (algebraMap O A π)) {φ : A →ₐ[O] A}
    (hφ : ∀ x, residue A (φ x) = residue A x ^ Nat.card (ResidueField O)) {v : Oˣ}
    (hv : ϖ = v * π) {w : Aˣ} (hw : φ w = algebraMap O A v * w) {ψ : A →ₐ[O] A}
    {c : Oˣ} (hψ : ψ w = algebraMap O A c * w) {σ : Gal(B/K)}
    (hσ : ∀ x, σ (algebraMap A B x) = algebraMap A B (ψ x)) :
    character K hϖ hg hL' σ = c * character K hπ hf hL σ := by
  have : IsLocalHom (algebraMap O A) :=
    TauCeti.IsDiscreteValuationRing.isLocalHom_of_not_isUnit_map _ hπ hA.not_isUnit
  obtain ⟨θ, hθ₁, hθψ⟩ := hf.isLubinTateSeries.exists_formalModuleHom_map_eq_subst_act
    hg.isLubinTateSeries hπ hϖ hA hφ hv hw
  have hθ₀ := θ.zero_constantCoeff
  have hkey {ψ : A →ₐ[O] A} {c : O} (h : ψ w = algebraMap O A c * w) :=
    map_subst_act_eq hπ hϖ hf.isLubinTateSeries hg.isLubinTateSeries θ (hθψ ψ c h)
  have hθfg : ((g.map (algebraMap O A) : A[X]) : PowerSeries A).subst θ.toPowerSeries =
      (θ.toPowerSeries.map (φ : A →+* A)).subst
        ((f.map (algebraMap O A) : A[X]) : PowerSeries A) := by
    have h := hkey hw π
    rw [← hv, IsLubinTateSeries.formalModule_act_uniformizer,
      IsLubinTateSeries.formalModule_act_uniformizer] at h
    simpa only [polynomial_map_coe] using h.symm
  have hfix (h : O[X]) : (h.map (algebraMap O A)).map (φ : A →+* A) = h.map (algebraMap O A) := by
    rw [Polynomial.map_map, φ.comp_algebraMap]
  rw [Units.ext_iff, Units.val_mul]
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr fun m ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right m.le_succ ?_
  -- `t` is a torsion point of `F_f` of exact level `m + 1`, and `θ(t)` is one of `F_g`
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hf (hL (m + 1))
  have htA := (aeval_iterate_comp_map_algebraMap (S := A) f (m + 1) t).trans ht
  have hlevel (k : ℕ) := aeval_aevalRoot_iterate_eq_zero_iff (hf.map (algebraMap O A) rfl)
    (hfix f) (hfix g) w.isUnit
    (isSemilinearLubinTateInterpolant_unit_iff.mpr ⟨hθ₀, hθ₁, hθfg⟩) k htA
  simp only [aeval_iterate_comp_map_algebraMap] at hlevel
  have hs := (hlevel _).mpr ht
  exact (character_sub_mem_iff hϖ hg hL' σ hs ((hlevel m).not.mpr ht') _).mpr <|
    apply_aevalRoot_eq hπ hf hL hϖ hg hσ hθ₀ (hkey hψ _) htA hs

end TauCeti.IsLubinTatePolynomial
