/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.ModuleDecomposition
public import TauCeti.RingTheory.DedekindDomain.PseudoBasis
public import TauCeti.RingTheory.DedekindDomain.SteinitzClass
import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv

/-!
# Steinitz classification of finite flat modules and lattices over a Dedekind domain

Over a Dedekind domain `R`, a finite flat module `M` of generic rank `n ≥ 1` decomposes as
`Rⁿ⁻¹ × I` for any nonzero ideal `I` representing the Steinitz class `Module.steinitzClass R M`
(`Module.nonempty_linearEquiv_fin_prod_ideal`). Repeated application of Steinitz's product
identity `I × J ≃ R × IJ` (`FractionalIdeal.nonempty_prod_linearEquiv_prod_mul`) collapses the
ideal factors of `Module.exists_linearEquiv_pi_ideal` into a single factor in the class of their
product, and any two nonzero ideals in the same ideal class are isomorphic as `R`-modules.

Consequently, two finite flat `R`-modules are isomorphic if and only if they have the same
rank and the same Steinitz class
(`Module.nonempty_linearEquiv_iff_finrank_and_steinitzClass`), and a finite flat `R`-module is free
if and only if its Steinitz class is trivial (`Module.free_iff_steinitzClass_eq_one`). The
corresponding statements for full lattices in a finite-dimensional vector space over the fraction
field `K` follow as specializations.

## Main results

* `FractionalIdeal.nonempty_linearEquiv_of_classGroup_mk_eq`: invertible fractional ideals in the
  same ideal class are `R`-linearly isomorphic.
* `Ideal.nonempty_linearEquiv_of_classGroup_mk0_eq`: nonzero ideals in the same ideal class are
  `R`-linearly isomorphic.
* `Module.nonempty_linearEquiv_fin_prod_ideal`: a finite flat `R`-module of positive rank `n` is
  isomorphic to `(Fin (n - 1) → R) × I` for any ideal `I` in its Steinitz class.
* `Module.nonempty_linearEquiv_iff_finrank_and_steinitzClass`: classification of finite flat
  `R`-modules by rank and Steinitz class.
* `Module.free_iff_steinitzClass_eq_one`: a finite flat `R`-module is free iff its Steinitz class
  is `1`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  Theorem 9.3.9 and Exercise 9.7.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter I, §3,
  Propositions 3.4–3.5.
-/

public section

open Module Submodule
open scoped nonZeroDivisors TensorProduct

section IdealEquiv

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Invertible fractional ideals in the same ideal class are `R`-linearly isomorphic. -/
theorem FractionalIdeal.nonempty_linearEquiv_of_classGroup_mk_eq [IsDomain R]
    {I J : (FractionalIdeal R⁰ K)ˣ} (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    Nonempty ((I : FractionalIdeal R⁰ K) ≃ₗ[R] (J : FractionalIdeal R⁰ K)) := by
  have h1 : ClassGroup.mk K (J * I⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hprin : ((J * I⁻¹ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K).IsPrincipal :=
    ClassGroup.mk_eq_one_iff.mp h1
  let x : K := Submodule.IsPrincipal.generator ((J * I⁻¹ : (FractionalIdeal R⁰ K)ˣ) : Submodule R K)
  have hx : ((J * I⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ x :=
    FractionalIdeal.eq_spanSingleton_of_principal _
  have hx0 : x ≠ 0 := by
    intro h0
    apply (J * I⁻¹).ne_zero
    rw [hx, h0, map_zero]
  have heq : FractionalIdeal.spanSingleton R⁰ x * (I : FractionalIdeal R⁰ K) =
      (J : FractionalIdeal R⁰ K) := by
    rw [← hx, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨(spanSingletonMulEquiv (R := R) (IsRegular.of_ne_zero hx0).left
    (I : FractionalIdeal R⁰ K)).trans
    (LinearEquiv.ofEq _ _ (congrArg coeToSubmodule heq))⟩

/-- Nonzero integral ideals of a Dedekind domain in the same ideal class are `R`-linearly
isomorphic. -/
theorem Ideal.nonempty_linearEquiv_of_classGroup_mk0_eq [IsDedekindDomain R]
    {I J : (Ideal R)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    Nonempty ((I : Ideal R) ≃ₗ[R] (J : Ideal R)) := by
  have hK : ClassGroup.mk (FractionRing R) (FractionalIdeal.mk0 (FractionRing R) I) =
      ClassGroup.mk (FractionRing R) (FractionalIdeal.mk0 (FractionRing R) J) := by
    simpa [ClassGroup.mk_mk0] using h
  obtain ⟨e⟩ := FractionalIdeal.nonempty_linearEquiv_of_classGroup_mk_eq hK
  exact ⟨(FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) (I : Ideal R)).symm.trans
    e |>.trans (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) (J : Ideal R))⟩

end IdealEquiv

namespace Module

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Collapsing a finite product of `n + 1` nonzero ideals of a Dedekind domain into `Rⁿ × ∏ Iᵢ`
via Steinitz's product identity. -/
theorem nonempty_pi_ideal_linearEquiv_fin_prod_ideal :
    ∀ {n : ℕ} (J : Fin (n + 1) → (Ideal R)⁰),
      Nonempty (((i : Fin (n + 1)) → (J i : Ideal R)) ≃ₗ[R]
        (Fin n → R) × ((∏ i, J i : (Ideal R)⁰) : Ideal R))
  | 0, J => by
    have hprod : (J (default : Fin 1) : Ideal R) = ((∏ i, J i : (Ideal R)⁰) : Ideal R) := by
      simp
    let e0 : ((i : Fin 1) → (J i : Ideal R)) ≃ₗ[R]
        ((∏ i, J i : (Ideal R)⁰) : Ideal R) :=
      (LinearEquiv.piUnique R fun i : Fin 1 ↦ (J i : Ideal R)).trans
        (LinearEquiv.ofEq _ _ hprod)
    exact ⟨e0.trans
      ((LinearEquiv.prodUnique (R := R) (M := ((∏ i, J i : (Ideal R)⁰) : Ideal R))
        (M₂ := Fin 0 → R)).symm.trans (LinearEquiv.prodComm R _ _))⟩
  | n + 1, J => by
    obtain ⟨e_tail⟩ := nonempty_pi_ideal_linearEquiv_fin_prod_ideal (fun i : Fin (n + 1) ↦ J i.succ)
    let P := ∏ i : Fin (n + 1), J i.succ
    have hJ0 : IsUnit ((J 0 : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) := by
      refine Ne.isUnit ?_
      rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
      exact mem_nonZeroDivisors_iff_ne_zero.mp (J 0).property
    have hP0 : ((P : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) ≠ 0 := by
      rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
      exact mem_nonZeroDivisors_iff_ne_zero.mp P.property
    obtain ⟨e_prod⟩ := FractionalIdeal.nonempty_prod_linearEquiv_prod_mul hJ0 hP0
    let e0 := (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) (J 0 : Ideal R)).symm
    let eP := (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) (P : Ideal R)).symm
    have hprod_eq : ((J 0 : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) *
        ((P : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) =
        (((∏ i : Fin (n + 2), J i : (Ideal R)⁰) : Ideal R) :
          FractionalIdeal R⁰ (FractionRing R)) := by
      rw [← FractionalIdeal.coeIdeal_mul]
      congr 1
      rw [Fin.prod_univ_succ]
      rfl
    let eJP := FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R)
      ((∏ i : Fin (n + 2), J i : (Ideal R)⁰) : Ideal R)
    let e_merge : ((J 0 : Ideal R) × (P : Ideal R)) ≃ₗ[R]
        R × ((∏ i : Fin (n + 2), J i : (Ideal R)⁰) : Ideal R) :=
      (e0.prodCongr eP).trans e_prod |>.trans
        ((LinearEquiv.refl R R).prodCongr
          ((LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hprod_eq)).trans eJP))
    let e_split : ((i : Fin (n + 2)) → (J i : Ideal R)) ≃ₗ[R]
        (Fin n → R) × ((J 0 : Ideal R) × (P : Ideal R)) :=
      (Fin.consLinearEquiv R (fun i ↦ (J i : Ideal R))).symm.trans
        ((LinearEquiv.refl R _).prodCongr e_tail) |>.trans
        (LinearEquiv.prodAssoc R (J 0 : Ideal R) (Fin n → R) (P : Ideal R)).symm |>.trans
        ((LinearEquiv.prodComm R (J 0 : Ideal R) (Fin n → R)).prodCongr
          (LinearEquiv.refl R _)) |>.trans
        (LinearEquiv.prodAssoc R (Fin n → R) (J 0 : Ideal R) (P : Ideal R))
    let e_fin : ((Fin n → R) × R) ≃ₗ[R] (Fin (n + 1) → R) :=
      (LinearEquiv.prodComm R (Fin n → R) R).trans
        (Fin.consLinearEquiv R (fun _ : Fin (n + 1) ↦ R))
    exact ⟨e_split.trans ((LinearEquiv.refl R (Fin n → R)).prodCongr e_merge) |>.trans
      (LinearEquiv.prodAssoc R (Fin n → R) R _).symm |>.trans
      (e_fin.prodCongr (LinearEquiv.refl R _))⟩

variable (R)

/-- A finite flat `R`-module of positive rank `n` is isomorphic to `Rⁿ⁻¹ × I` for any nonzero
integral ideal `I` representing its Steinitz class. -/
theorem nonempty_linearEquiv_fin_prod_ideal (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (hn : 0 < Module.finrank K (K ⊗[R] M))
    {I : (Ideal R)⁰} (hI : ClassGroup.mk0 I = steinitzClass R M) :
    Nonempty (M ≃ₗ[R] (Fin (Module.finrank K (K ⊗[R] M) - 1) → R) × (I : Ideal R)) := by
  set n := Module.finrank K (K ⊗[R] M)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_linearEquiv_pi_ideal R K M
  let J₀ : Fin n → (Ideal R)⁰ := fun i ↦ ⟨J i, mem_nonZeroDivisors_of_ne_zero (hJ i)⟩
  let e_cast : ((i : Fin n) → (J₀ i : Ideal R)) ≃ₗ[R]
      ((i : Fin (m + 1)) → (J₀ ((Fin.castOrderIso hm.symm).toEquiv i) : Ideal R)) :=
    (LinearEquiv.piCongrLeft R (fun i ↦ (J₀ i : Ideal R))
      (Fin.castOrderIso hm.symm).toEquiv).symm
  obtain ⟨e_coll⟩ := nonempty_pi_ideal_linearEquiv_fin_prod_ideal
    (fun i ↦ J₀ ((Fin.castOrderIso hm.symm).toEquiv i))
  have hste : ClassGroup.mk0 (∏ i, J₀ ((Fin.castOrderIso hm.symm).toEquiv i)) =
      ClassGroup.mk0 I := by
    rw [Equiv.prod_comp (Fin.castOrderIso hm.symm).toEquiv J₀,
      hI, steinitzClass_eq_of_linearEquiv_pi R M (J := J₀) e]
  obtain ⟨eI⟩ := Ideal.nonempty_linearEquiv_of_classGroup_mk0_eq hste
  let e_fin : (Fin m → R) ≃ₗ[R] (Fin (n - 1) → R) :=
    LinearEquiv.funCongrLeft R R (Fin.castOrderIso (by omega)).toEquiv.symm
  exact ⟨e.trans e_cast |>.trans e_coll |>.trans (e_fin.prodCongr eI)⟩

/-- A finite flat `R`-module of positive rank `n` decomposes as `Rⁿ⁻¹ × I` for some nonzero ideal
`I` representing its Steinitz class. -/
theorem exists_linearEquiv_fin_prod_ideal (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (hn : 0 < Module.finrank K (K ⊗[R] M)) :
    ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = steinitzClass R M ∧
      Nonempty (M ≃ₗ[R] (Fin (Module.finrank K (K ⊗[R] M) - 1) → R) × (I : Ideal R)) := by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (steinitzClass R M)
  exact ⟨I, hI, nonempty_linearEquiv_fin_prod_ideal R M hn hI⟩

/-- A finite flat `R`-module of positive rank `n` is isomorphic to `Rⁿ⁻¹ × 𝔞` for any invertible
fractional ideal `𝔞` in its Steinitz class. -/
theorem nonempty_linearEquiv_fin_prod_fractionalIdeal (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (hn : 0 < Module.finrank K (K ⊗[R] M))
    {𝔞 : (FractionalIdeal R⁰ K)ˣ} (h𝔞 : ClassGroup.mk K 𝔞 = steinitzClass R M) :
    Nonempty (M ≃ₗ[R] (Fin (Module.finrank K (K ⊗[R] M) - 1) → R) ×
      (𝔞 : FractionalIdeal R⁰ K)) := by
  obtain ⟨I, hI, ⟨eI⟩⟩ := exists_linearEquiv_fin_prod_ideal (K := K) R M hn
  have hcls : ClassGroup.mk K (FractionalIdeal.mk0 K I) = ClassGroup.mk K 𝔞 := by
    rw [ClassGroup.mk_mk0, hI, h𝔞]
  obtain ⟨e𝔞⟩ := FractionalIdeal.nonempty_linearEquiv_of_classGroup_mk_eq hcls
  let e_coe := (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := K) (I : Ideal R)).symm
  exact ⟨eI.trans ((LinearEquiv.refl R _).prodCongr (e_coe.trans e𝔞))⟩

/-- Rank-two specialization: a finite flat `R`-module of generic rank `2` is isomorphic to
`R × 𝔞` for any invertible fractional ideal `𝔞` in its Steinitz class. -/
theorem nonempty_linearEquiv_prod_fractionalIdeal_of_finrank_eq_two (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Flat R M] (hn : Module.finrank K (K ⊗[R] M) = 2)
    {𝔞 : (FractionalIdeal R⁰ K)ˣ} (h𝔞 : ClassGroup.mk K 𝔞 = steinitzClass R M) :
    Nonempty (M ≃ₗ[R] R × (𝔞 : FractionalIdeal R⁰ K)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_fin_prod_fractionalIdeal R M (hn ▸ by decide) h𝔞
  have h1 : Module.finrank K (K ⊗[R] M) - 1 = 1 := by omega
  let e1 : (Fin (Module.finrank K (K ⊗[R] M) - 1) → R) ≃ₗ[R] R :=
    (LinearEquiv.funCongrLeft R R (Fin.castOrderIso h1).toEquiv.symm).trans
      (LinearEquiv.funUnique (Fin 1) R R)
  exact ⟨e.trans (e1.prodCongr (LinearEquiv.refl R _))⟩

/-- **Classification of finite flat modules over a Dedekind domain.** Two finite flat modules are
isomorphic if and only if they have the same rank and the same Steinitz class. -/
theorem nonempty_linearEquiv_iff_finrank_and_steinitzClass (M N : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Flat R N] :
    Nonempty (M ≃ₗ[R] N) ↔
      Module.finrank R M = Module.finrank R N ∧ steinitzClass R M = steinitzClass R N := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.finrank_eq, steinitzClass_congr e⟩
  · rintro ⟨hrank, hste⟩
    rw [(TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq.symm,
      (TensorProduct.isBaseChange R N (FractionRing R)).finrank_eq.symm] at hrank
    rcases Nat.eq_zero_or_pos (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M)) with
      h0 | hpos
    · have h0N : Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) = 0 := hrank.symm.trans h0
      rw [(TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq] at h0
      rw [(TensorProduct.isBaseChange R N (FractionRing R)).finrank_eq] at h0N
      have : Subsingleton M := Module.finrank_zero_iff.mp h0
      have : Subsingleton N := Module.finrank_zero_iff.mp h0N
      exact ⟨LinearEquiv.ofSubsingleton M N⟩
    · obtain ⟨I, hI, ⟨eM⟩⟩ := exists_linearEquiv_fin_prod_ideal (K := FractionRing R) R M hpos
      have hposN : 0 < Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) := hrank ▸ hpos
      obtain ⟨eN⟩ := nonempty_linearEquiv_fin_prod_ideal (K := FractionRing R) R N hposN
        (hI.trans hste)
      let e_fin :
          (Fin (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) - 1) → R) ≃ₗ[R]
            (Fin (Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) - 1) → R) :=
        LinearEquiv.funCongrLeft R R (Equiv.cast (congrArg (fun m ↦ Fin (m - 1)) hrank.symm))
      exact ⟨eM.trans ((e_fin.prodCongr (LinearEquiv.refl R _)).trans eN.symm)⟩

/-- **Freeness criterion.** A finite flat module over a Dedekind domain is free if and only if
its Steinitz class is trivial. -/
theorem free_iff_steinitzClass_eq_one (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] :
    Module.Free R M ↔ steinitzClass R M = 1 := by
  refine ⟨fun _ ↦ steinitzClass_eq_one_of_free R M, fun hste ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M)) with h0 | hpos
  · rw [(TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq] at h0
    have : Subsingleton M := Module.finrank_zero_iff.mp h0
    exact Module.Free.of_subsingleton R M
  · have h1 : ClassGroup.mk0 (1 : (Ideal R)⁰) = steinitzClass R M := by
      rw [map_one, hste]
    obtain ⟨e⟩ := nonempty_linearEquiv_fin_prod_ideal (K := FractionRing R) R M hpos h1
    let eTop : ((1 : (Ideal R)⁰) : Ideal R) ≃ₗ[R] R :=
      (LinearEquiv.ofEq _ _ (by simp [Ideal.one_eq_top])).trans Submodule.topEquiv
    exact Module.Free.of_equiv (e.trans ((LinearEquiv.refl R _).prodCongr eTop)).symm

end Module

namespace Submodule

variable {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Every `R`-submodule of a vector space over the fraction field `K` is flat. -/
theorem flat_of_isFractionRing (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module K V] [IsScalarTower R K V] (L : Submodule R V) : Module.Flat R L := by
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  infer_instance

/-- A full `R`-lattice in a `K`-vector space of positive dimension `n` is isomorphic to
`Rⁿ⁻¹ × 𝔞` for any invertible fractional ideal `𝔞` representing its Steinitz class. -/
theorem nonempty_linearEquiv_fin_prod_fractionalIdeal_of_fg (L : Submodule R V)
    (hspan : span K (L : Set V) = ⊤) (hn : 0 < Module.finrank K V)
    [Module.Finite R L] [Module.Flat R L] {𝔞 : (FractionalIdeal R⁰ K)ˣ}
    (h𝔞 : ClassGroup.mk K 𝔞 = Module.steinitzClass R L) :
    Nonempty (L ≃ₗ[R] (Fin (Module.finrank K V - 1) → R) × (𝔞 : FractionalIdeal R⁰ K)) := by
  have hfin : Module.finrank K (K ⊗[R] L) = Module.finrank K V := by
    rw [(TensorProduct.isBaseChange R L K).finrank_eq, Submodule.finrank_eq_finrank K L hspan]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_fin_prod_fractionalIdeal (K := K) R (↥L) (hfin ▸ hn) h𝔞
  let e_fin : (Fin (Module.finrank K (K ⊗[R] L) - 1) → R) ≃ₗ[R]
      (Fin (Module.finrank K V - 1) → R) :=
    LinearEquiv.funCongrLeft R R (Equiv.cast (congrArg (fun m ↦ Fin (m - 1)) hfin.symm))
  exact ⟨e.trans (e_fin.prodCongr (LinearEquiv.refl R _))⟩

/-- A full `R`-lattice in a `K`-vector space of positive dimension `n` is isomorphic to `Rⁿ⁻¹ × 𝔞`
for some invertible fractional ideal `𝔞`. -/
theorem exists_linearEquiv_fin_prod_fractionalIdeal_of_fg (L : Submodule R V) (hL : L.FG)
    (hspan : span K (L : Set V) = ⊤) (hn : 0 < Module.finrank K V) :
    ∃ 𝔞 : (FractionalIdeal R⁰ K)ˣ,
      Nonempty (L ≃ₗ[R] (Fin (Module.finrank K V - 1) → R) × (𝔞 : FractionalIdeal R⁰ K)) := by
  have : Module.Finite R L := Module.Finite.of_fg hL
  have : Module.Flat R L := flat_of_isFractionRing K L
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Module.steinitzClass R (↥L))
  refine ⟨FractionalIdeal.mk0 K I,
    nonempty_linearEquiv_fin_prod_fractionalIdeal_of_fg (K := K) L hspan hn ?_⟩
  rw [ClassGroup.mk_mk0, hI]

end Submodule
