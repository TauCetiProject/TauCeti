/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Basis
public import TauCeti.RingTheory.Etale.Lifting
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Taylor jets in étale coordinates

An étale coordinate map has a unique Taylor lift into the truncated polynomial ring with
shifted coordinates. The lift commutes with specialization of its coefficients.
-/

public section

namespace MvPolynomial

variable {σ k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C]

/-- Jets of total degree at most n, as a quotient ring with its coefficient algebra structure. -/
abbrev TruncatedJet (σ R : Type*) [CommRing R] (n : ℕ) :=
  MvPolynomial σ R ⧸ idealOfVars σ R ^ (n + 1)

/-- The constant coefficient of a truncated jet. -/
noncomputable def jetAugmentation (R : Type*) [CommRing R] (n : ℕ) : TruncatedJet σ R n →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ { toRingHom := constantCoeff, commutes' := by simp } fun p hp ↦ by
    have h : p ∈ idealOfVars σ R := Ideal.pow_le_self (Nat.succ_ne_zero n) hp
    exact RingHom.mem_ker.mp ((ker_constantCoeff (σ := σ) (R := R)).symm ▸ h)

/-- The augmentation of a polynomial class is its constant coefficient. -/
@[simp]
theorem jetAugmentation_mk (R : Type*) [CommRing R] (n : ℕ) (p : MvPolynomial σ R) :
    jetAugmentation R n (Ideal.Quotient.mk _ p) = constantCoeff p :=
  (rfl)

/-- Every coefficient is the augmentation of a constant jet. -/
theorem jetAugmentation_surjective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Surjective (jetAugmentation (σ := σ) R n) :=
  fun r ↦ ⟨algebraMap R _ r, AlgHom.commutes _ r⟩

/-- The augmentation ideal vanishes to the next power after the degree of truncation. -/
theorem ker_jetAugmentation_pow (R : Type*) [CommRing R] (n : ℕ) :
    RingHom.ker (jetAugmentation (σ := σ) R n).toRingHom ^ (n + 1) = ⊥ := by
  have h := ker_eq_map_idealOfVars (aug := (jetAugmentation (σ := σ) R n).toRingHom)
    (Ideal.Quotient.mk_surjective (I := idealOfVars σ R ^ (n + 1))) (jetAugmentation_mk R n)
  calc
    RingHom.ker (jetAugmentation (σ := σ) R n).toRingHom ^ (n + 1) =
        ((idealOfVars σ R).map (Ideal.Quotient.mk _)) ^ (n + 1) := congrArg (· ^ (n + 1)) h
    _ = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]

variable [Algebra k A] [Algebra k B] [Algebra k C]

/-- The polynomial coordinate map with each coordinate translated by its value in the
coefficient ring. -/
noncomputable def shiftedJetCoordinates (x : σ → B) (n : ℕ) : MvPolynomial σ k →ₐ[k]
  TruncatedJet σ B n :=
  aeval (fun i ↦ algebraMap B _ (x i) + Ideal.Quotient.mk _ (X i))

/-- The value of the shifted coordinate map on a variable. -/
@[simp]
theorem shiftedJetCoordinates_X (x : σ → B) (n : ℕ) (i : σ) :
    shiftedJetCoordinates (k := k) x n (X i) =
      algebraMap B _ (x i) + Ideal.Quotient.mk _ (X i) :=
  aeval_X _ _

/-- The base change map on truncated jets induced by a coefficient homomorphism. -/
noncomputable def truncatedJetMap (φ : B →ₐ[k] C) (n : ℕ) :
    TruncatedJet σ B n →ₐ[k] TruncatedJet σ C n := by
  let m : MvPolynomial σ B →ₐ[k] MvPolynomial σ C :=
    { toRingHom := map φ.toRingHom
      commutes' := fun r ↦ by
        simp [IsScalarTower.algebraMap_apply k B (MvPolynomial σ B),
          IsScalarTower.algebraMap_apply k C (MvPolynomial σ C)] }
  exact Ideal.quotientMapₐ _ m (pow_idealOfVars_le_comap_map φ.toRingHom (n + 1))

/-- Base change on the class of a polynomial acts on its coefficients. -/
@[simp]
theorem truncatedJetMap_mk (φ : B →ₐ[k] C) (n : ℕ) (p : MvPolynomial σ B) :
    truncatedJetMap φ n (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (map φ.toRingHom p) :=
  (rfl)

/-- The coordinates of a jet in the monomial basis commute with coefficient change. -/
theorem jetMonomialBasis_equivFun_truncatedJetMap [Finite σ] (φ : B →ₐ[k] C) (n : ℕ)
    (z : TruncatedJet σ B n) (i : {d : σ →₀ ℕ // d.degree ≤ n}) :
    (jetMonomialBasis n).equivFun (truncatedJetMap φ n z) i =
      φ ((jetMonomialBasis n).equivFun z i) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp [coeff_map]

/-- The augmentation is natural in the coefficient ring. -/
theorem jetAugmentation_comp_truncatedJetMap (φ : B →ₐ[k] C) (n : ℕ) :
    ((jetAugmentation (σ := σ) C n).restrictScalars k).comp (truncatedJetMap φ n) =
      φ.comp ((jetAugmentation B n).restrictScalars k) := by
  apply AlgHom.ext
  intro p
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  simp [constantCoeff_eq, coeff_map]

/-- A formally étale coordinate map uniquely extends evaluation into Taylor jets with
prescribed coordinate values. -/
theorem existsUnique_etaleTaylor (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) :
    ∃! t : A →ₐ[k] TruncatedJet σ B n,
      ((jetAugmentation B n).restrictScalars k).comp t = f ∧
        t.comp (aeval x) = shiftedJetCoordinates (f ∘ x) n := by
  refine (aeval x).existsUnique_lift_of_surjective_of_formallyEtale hx
    ((jetAugmentation B n).restrictScalars k) (jetAugmentation_surjective B n)
    ⟨n + 1, ker_jetAugmentation_pow B n⟩ (shiftedJetCoordinates (f ∘ x) n) f ?_
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- The Taylor homomorphism determined by a formally étale coordinate map and evaluation. -/
noncomputable def etaleTaylor (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) :
    A →ₐ[k] TruncatedJet σ B n :=
  Classical.choose (existsUnique_etaleTaylor x hx f n).exists

/-- Taking the constant coefficient of the Taylor homomorphism recovers evaluation. -/
@[simp]
theorem jetAugmentation_comp_etaleTaylor (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) :
    ((jetAugmentation B n).restrictScalars k).comp (etaleTaylor x hx f n) = f :=
  (Classical.choose_spec (existsUnique_etaleTaylor x hx f n).exists).1

/-- The Taylor homomorphism sends the coordinate map to the shifted coordinate map. -/
theorem etaleTaylor_comp_aeval (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (n : ℕ) :
    (etaleTaylor x hx f n).comp (aeval x) = shiftedJetCoordinates (f ∘ x) n :=
  (Classical.choose_spec (existsUnique_etaleTaylor x hx f n).exists).2

/-- An algebra homomorphism into jets is the Taylor homomorphism if its augmentation and its
values on the étale coordinates agree with evaluation and the shifted coordinates. -/
theorem eq_etaleTaylor (x : σ → A) (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (f : A →ₐ[k] B) (n : ℕ) (t : A →ₐ[k] TruncatedJet σ B n)
    (haug : ((jetAugmentation B n).restrictScalars k).comp t = f)
    (hcoord : t.comp (aeval x) = shiftedJetCoordinates (f ∘ x) n) :
    t = etaleTaylor x hx f n :=
  (existsUnique_etaleTaylor x hx f n).unique ⟨haug, hcoord⟩
    ⟨jetAugmentation_comp_etaleTaylor x hx f n, etaleTaylor_comp_aeval x hx f n⟩

/-- The Taylor homomorphism commutes with specialization of the evaluation map. -/
theorem truncatedJetMap_comp_etaleTaylor (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) (g : B →ₐ[k] C) (n : ℕ) :
    (truncatedJetMap g n).comp (etaleTaylor x hx f n) = etaleTaylor x hx (g.comp f) n := by
  apply eq_etaleTaylor
  · rw [← AlgHom.comp_assoc, jetAugmentation_comp_truncatedJetMap,
      AlgHom.comp_assoc, jetAugmentation_comp_etaleTaylor]
  · rw [AlgHom.comp_assoc, etaleTaylor_comp_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    simp [← Ideal.Quotient.mk_algebraMap]

/-- The Taylor homomorphisms are compatible with degree truncation. -/
theorem factorₐ_comp_etaleTaylor (x : σ → A)
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (f : A →ₐ[k] B) {i j : ℕ}
    (h : i ≤ j) :
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.succ_le_succ h))).comp
      (etaleTaylor x hx f j) = etaleTaylor x hx f i := by
  let q : TruncatedJet σ B j →ₐ[k] TruncatedJet σ B i :=
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (Nat.succ_le_succ h))
  have hq : ((jetAugmentation B i).restrictScalars k).comp q =
      (jetAugmentation B j).restrictScalars k := by
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp [q]
  refine eq_etaleTaylor x hx f i (q.comp (etaleTaylor x hx f j)) ?_ ?_
  · rw [← AlgHom.comp_assoc, hq, jetAugmentation_comp_etaleTaylor]
  · rw [AlgHom.comp_assoc, etaleTaylor_comp_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    simp [q, ← Ideal.Quotient.mk_algebraMap]

end MvPolynomial
