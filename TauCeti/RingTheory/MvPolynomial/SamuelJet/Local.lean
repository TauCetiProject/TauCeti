/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Etale
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Taylor jets of formally étale coordinate algebras at a point

If evaluation is surjective with formally étale coefficient algebra, the degree-n Taylor
homomorphism identifies the quotient by the next power of the evaluation kernel with
truncated polynomials over the coefficient algebra.
-/

public section

namespace MvPolynomial

variable {σ k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- At each finite order, Taylor evaluation descends to the quotient by the matching power
of the evaluation kernel. -/
noncomputable def etaleTaylorDescend (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) :
    A ⧸ RingHom.ker f.toRingHom ^ (n + 1) →ₐ[k] TruncatedJet σ B n := by
  let t := etaleTaylor x hx f n
  have hm : (RingHom.ker f.toRingHom).map t.toRingHom ≤
      RingHom.ker (jetAugmentation (σ := σ) B n).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact RingHom.mem_ker.mpr ((AlgHom.congr_fun
      (jetAugmentation_comp_etaleTaylor x hx f n) a).trans (RingHom.mem_ker.mp ha))
  have hz : (RingHom.ker f.toRingHom ^ (n + 1)).map t.toRingHom ≤ ⊥ := by
    rw [Ideal.map_pow, ← ker_jetAugmentation_pow (σ := σ) B n]
    exact pow_le_pow_left hm _
  exact Ideal.Quotient.liftₐ _ t fun a ha ↦ Ideal.mem_bot.mp
    (hz (Ideal.mem_map_of_mem t.toRingHom ha))

/-- On a representative, the descended map is Taylor evaluation. -/
theorem etaleTaylorDescend_mk (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) (a : A) :
    etaleTaylorDescend x hx f n (Ideal.Quotient.mk _ a) = etaleTaylor x hx f n a :=
  (rfl)

/-- When the coefficient algebra is formally étale over the base, the descended Taylor
homomorphism of a surjective evaluation is bijective. -/
theorem etaleTaylorDescend_bijective [Algebra.FormallyEtale k B] (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (n : ℕ) :
    Function.Bijective (etaleTaylorDescend x hx f n) := by
  let I := RingHom.ker f.toRingHom
  let Q := A ⧸ I ^ (n + 1)
  let q : A →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  let π : Q →ₐ[k] B := Ideal.Quotient.liftₐ _ f fun a ha ↦
    RingHom.mem_ker.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) ha)
  have hπq : π.comp q = f := Ideal.Quotient.liftₐ_comp _ _ _
  have hπ : Function.Surjective π := fun b ↦ by
    obtain ⟨a, ha⟩ := hf b
    exact ⟨q a, (AlgHom.congr_fun hπq a).trans ha⟩
  have hker : RingHom.ker π.toRingHom = I.map q.toRingHom := by
    rw [← Ideal.map_comap_of_surjective q.toRingHom (Ideal.Quotient.mkₐ_surjective k _)
      (RingHom.ker π.toRingHom)]
    congr 1
  have hpow : RingHom.ker π.toRingHom ^ (n + 1) = ⊥ := by
    rw [hker, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  -- First lift the coefficients through the nilpotent thickening of the evaluation.
  have hF := Algebra.FormallyEtale.existsUnique_lift_of_surjective π hπ
    ⟨n + 1, hpow⟩ (AlgHom.id k B)
  let s := Classical.choose hF.exists
  have hs : π.comp s = AlgHom.id k B := Classical.choose_spec hF.exists
  let : Algebra B Q := s.toRingHom.toAlgebra
  let : IsScalarTower k B Q := IsScalarTower.of_algebraMap_eq' s.comp_algebraMap.symm
  let πB : Q →ₐ[B] B :=
    { toRingHom := π.toRingHom, commutes' := fun b ↦ AlgHom.congr_fun hs b }
  let u : σ → Q := fun i ↦ q (x i) - s (f (x i))
  have hu (i : σ) : u i ∈ RingHom.ker π.toRingHom := by
    apply RingHom.mem_ker.mpr
    simp only [u, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    have h₁ : π (q (x i)) = f (x i) := AlgHom.congr_fun hπq _
    have h₂ : π (s (f (x i))) = f (x i) := AlgHom.congr_fun hs _
    rw [h₁, h₂, sub_self]
  -- The centered coordinates lie in the augmentation kernel, so their products truncate.
  let p : MvPolynomial σ B →ₐ[B] Q := aeval u
  have hp : (idealOfVars σ B ^ (n + 1)).map p.toRingHom ≤ ⊥ := by
    have hm : (idealOfVars σ B).map p.toRingHom ≤ RingHom.ker π.toRingHom := by
      rw [show (idealOfVars σ B).map p.toRingHom = Ideal.span (Set.range u)
        from map_aeval_idealOfVars u]
      exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hu i)
    rw [Ideal.map_pow, ← hpow]
    exact pow_le_pow_left hm _
  let ψ : TruncatedJet σ B n →ₐ[B] Q := Ideal.Quotient.liftₐ _ p fun a ha ↦
    Ideal.mem_bot.mp (hp (Ideal.mem_map_of_mem p.toRingHom ha))
  have hψ (a : MvPolynomial σ B) : ψ (Ideal.Quotient.mk _ a) = p a := (rfl)
  let aug := jetAugmentation (σ := σ) B n
  have hψaug : πB.comp ψ = aug := by
    have hgen : (πB.comp ψ).comp (Ideal.Quotient.mkₐ B _) =
        aug.comp (Ideal.Quotient.mkₐ B _) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hπu : πB (u i) = 0 := RingHom.mem_ker.mp (hu i)
      simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ, p, aeval_X, aug,
        jetAugmentation_mk, constantCoeff_X] using hπu
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hgen a
  -- The inverse has the prescribed augmentation and coordinates.
  let φ := etaleTaylorDescend x hx f n
  let t := etaleTaylor x hx f n
  have hφq : φ.comp q = t := AlgHom.ext fun a ↦ etaleTaylorDescend_mk x hx f n a
  have hcompatible : f.comp (aeval x) = π.comp (q.comp (aeval x)) := by
    rw [← AlgHom.comp_assoc, hπq]
  have hleft : (ψ.restrictScalars k).comp t = q := by
    refine ((aeval x).existsUnique_lift_of_surjective_of_formallyEtale
      hx π hπ ⟨n + 1, hpow⟩ (q.comp (aeval x)) f hcompatible).unique
      ⟨?_, ?_⟩ ⟨hπq, rfl⟩
    · have hψk : π.comp (ψ.restrictScalars k) = aug.restrictScalars k :=
        AlgHom.ext fun a ↦ AlgHom.congr_fun hψaug a
      rw [← AlgHom.comp_assoc, hψk, jetAugmentation_comp_etaleTaylor]
    · rw [AlgHom.comp_assoc, etaleTaylor_comp_aeval]
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, shiftedJetCoordinates_X, Function.comp_apply,
        AlgHom.restrictScalars_apply, map_add, AlgHom.commutes, hψ, p, aeval_X, u]
      -- The scalar map is the lifted section by the local choice of algebra structure.
      rw [show algebraMap B Q (f (x i)) = s (f (x i)) from rfl]
      abel
  -- The forward map preserves the lifted coefficient section by uniqueness.
  have hφaug : (aug.restrictScalars k).comp φ = π := by
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h₁ : aug (t a) = f a := AlgHom.congr_fun (jetAugmentation_comp_etaleTaylor x hx f n) a
    have h₂ : π (Ideal.Quotient.mk (I ^ (n + 1)) a) = f a := AlgHom.congr_fun hπq a
    have he : φ (Ideal.Quotient.mk (I ^ (n + 1)) a) = t a := etaleTaylorDescend_mk x hx f n a
    exact (congrArg aug he).trans (h₁.trans h₂.symm)
  let c : B →ₐ[k] TruncatedJet σ B n := IsScalarTower.toAlgHom k B _
  have hc : φ.comp s = c := by
    refine (Algebra.FormallyEtale.existsUnique_lift_of_surjective
      (aug.restrictScalars k) (jetAugmentation_surjective B n)
      ⟨n + 1, ker_jetAugmentation_pow B n⟩ (AlgHom.id k B)).unique ?_ ?_
    · rw [← AlgHom.comp_assoc, hφaug, hs]
    · exact AlgHom.ext fun b ↦ AlgHom.commutes aug b
  let φB : Q →ₐ[B] TruncatedJet σ B n :=
    { toRingHom := φ.toRingHom, commutes' := fun b ↦ AlgHom.congr_fun hc b }
  -- Once the coefficient section is preserved, the reverse composite is determined on X.
  have hright : φB.comp ψ = AlgHom.id B _ := by
    have hgen : (φB.comp ψ).comp (Ideal.Quotient.mkₐ B _) = Ideal.Quotient.mkₐ B _ := by
      apply MvPolynomial.algHom_ext
      intro i
      have hcoord := AlgHom.congr_fun (etaleTaylor_comp_aeval x hx f n) (X i)
      simp only [AlgHom.comp_apply, aeval_X, shiftedJetCoordinates_X, Function.comp_apply]
        at hcoord
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ, p, aeval_X, u, map_sub]
      have h₁ : φB (q (x i)) = t (x i) := AlgHom.congr_fun hφq (x i)
      have h₂ : φB (s (f (x i))) = algebraMap B _ (f (x i)) :=
        AlgHom.congr_fun hc (f (x i))
      rw [h₁, h₂, hcoord]
      exact add_sub_cancel_left _ _
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hgen a
  refine ⟨Function.LeftInverse.injective (g := ψ) ?_, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have he : φ (Ideal.Quotient.mk (I ^ (n + 1)) a) = t a := etaleTaylorDescend_mk x hx f n a
    exact (congrArg ψ he).trans (AlgHom.congr_fun hleft a)
  · exact fun b ↦ ⟨ψ b, AlgHom.congr_fun hright b⟩

/-- At a surjective evaluation to a formally étale coefficient algebra, Taylor coordinates
identify every finite local quotient with its truncated polynomial algebra. -/
noncomputable def etaleTaylorQuotientEquiv [Algebra.FormallyEtale k B] (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (n : ℕ) :
    (A ⧸ (RingHom.ker f.toRingHom ^ (n + 1))) ≃ₐ[k] TruncatedJet σ B n :=
  AlgEquiv.ofBijective _ (etaleTaylorDescend_bijective x hx f hf n)

/-- The finite Taylor isomorphism sends the class of any element to its Taylor jet. -/
theorem etaleTaylorQuotientEquiv_mk [Algebra.FormallyEtale k B] (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B)
    (hf : Function.Surjective f) (n : ℕ) (a : A) :
    etaleTaylorQuotientEquiv x hx f hf n (Ideal.Quotient.mk _ a) = etaleTaylor x hx f n a :=
  etaleTaylorDescend_mk x hx f n a

end MvPolynomial
