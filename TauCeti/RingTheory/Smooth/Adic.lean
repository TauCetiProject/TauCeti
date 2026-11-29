/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Lift

/-!
# Adic formal smoothness

`TauCeti.Algebra.AdicFormallySmooth` tests square-zero lifting against discrete rings, expressing
continuity by vanishing on an ideal power. Its `exists_lift` theorem uses
`AlgHom.kerSquareLift` and `MvPolynomial.exists_comp_eq_of_surjective` to allow test rings in
any universe, adapting the polynomial presentation in `Algebra.FormallySmooth.comp_surjective`,
and `Ideal.IsNilpotent.induction_on` to allow nilpotent ideals.
Its `exists_lift_adic` theorem uses
`IsAdicComplete.liftAlgHom` to extend lifting to complete adic test rings
(Stacks Project, Definition 15.38.3 and Lemma 15.38.5).
-/

public section

universe u v

/-- A lift through `π` of `e.symm.toAlgHom.comp f` is a lift through `q` of `f`
when `q` factors as `e.toAlgHom.comp π`. -/
private theorem AlgEquiv.comp_lift_eq {R A B P Q : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Semiring P] [Semiring Q]
    [Algebra R A] [Algebra R B] [Algebra R P] [Algebra R Q]
    (e : Q ≃ₐ[R] P) {π : B →ₐ[R] Q} {q : B →ₐ[R] P}
    {f : A →ₐ[R] P} {g : A →ₐ[R] B} (he : e.toAlgHom.comp π = q)
    (hg : π.comp g = e.symm.toAlgHom.comp f) : q.comp g = f := by
  rw [← he, AlgHom.comp_assoc, hg]
  exact AlgHom.ext fun x ↦ e.apply_symm_apply (f x)

namespace TauCeti
namespace Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {C D : Type*} [CommRing C] [Semiring D] [Algebra R C] [Algebra R D]

/-- Formal smoothness of `S` over `R` in the `K`-adic topology, tested against discrete rings.
In a square-zero lifting problem, continuity of a lift follows from continuity modulo the
square-zero ideal. See the Stacks Project, Definition 15.38.3 (07NI). -/
@[stacks 07NI, mk_iff]
structure AdicFormallySmooth (K : Ideal S) : Prop where
  /-- The discrete square-zero lifting property in the universe of the base and source. -/
  exists_lift_same_universe {C : Type max u v} [CommRing C] [Algebra R C]
    (J : Ideal C) (hJ : J ^ 2 = ⊥)
    (f : S →ₐ[R] C ⧸ J) (hf : ∃ m : ℕ, K ^ m ≤ RingHom.ker f.toRingHom) :
    ∃ g : S →ₐ[R] C, (Ideal.Quotient.mkₐ R J).comp g = f

namespace AdicFormallySmooth

open Ideal

variable {K : Ideal S}

/-- A map to a discrete square-zero quotient that kills a power of `K` admits a lift,
with no universe restriction on the test ring. -/
private theorem exists_lift_of_sq_eq_bot (h : AdicFormallySmooth (R := R) K)
    (J : Ideal C) (hJ : J ^ 2 = ⊥)
    (f : S →ₐ[R] C ⧸ J) (hf : ∃ m : ℕ, K ^ m ≤ RingHom.ker f.toRingHom) :
    ∃ g : S →ₐ[R] C, (Quotient.mkₐ R J).comp g = f := by
  obtain ⟨m, hm⟩ := hf
  let r := Quotient.mkₐ R (K ^ m)
  let f₀ := Quotient.liftₐ (K ^ m) f (fun _ hx ↦ hm hx)
  have hf₀ : f₀.comp r = f := Quotient.liftₐ_comp _ _ _
  -- Lift to the square-zero thickening of the polynomial presentation of `S ⧸ K ^ m`.
  let p : MvPolynomial S R →ₐ[R] S ⧸ K ^ m := MvPolynomial.aeval r
  let N := RingHom.ker p.toRingHom
  have hp : Function.Surjective p.kerSquareLift := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mkₐ_surjective R (K ^ m) y
    exact ⟨Quotient.mkₐ R (N ^ 2) (MvPolynomial.X x),
      (AlgHom.kerSquareLift_mk p _).trans (MvPolynomial.aeval_X r x)⟩
  let L := RingHom.ker p.kerSquareLift.toRingHom
  let e : ((MvPolynomial S R ⧸ N ^ 2) ⧸ L) ≃ₐ[R] S ⧸ K ^ m :=
    Ideal.quotientKerAlgEquivOfSurjective hp
  have hL : L ^ 2 = ⊥ := by
    simp only [L, AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  have hr : K ^ m ≤ RingHom.ker (e.symm.toAlgHom.comp r).toRingHom :=
    ((RingHom.ker_equiv_comp r.toRingHom e.symm.toRingEquiv).trans (Quotient.mkₐ_ker R _)).ge
  obtain ⟨g, hg⟩ := h.exists_lift_same_universe L hL (e.symm.toAlgHom.comp r) ⟨m, hr⟩
  have he : e.toAlgHom.comp (Quotient.mkₐ R L) = p.kerSquareLift :=
    AlgHom.ext (Ideal.quotientKerAlgEquivOfSurjective_mk hp)
  have hpg : p.kerSquareLift.comp g = r := e.comp_lift_eq he hg
  -- Lift the polynomial map to `C`. Its kernel relation lands in `J`, so it kills `N ^ 2`.
  obtain ⟨a, ha⟩ := MvPolynomial.exists_comp_eq_of_surjective
    (Quotient.mkₐ_surjective R J) (f₀.comp p)
  have hN : N ≤ J.comap a.toRingHom := fun x hx ↦ by
    have hx₀ : p x = 0 := RingHom.mem_ker.mp hx
    have hzero : Ideal.Quotient.mk J (a x) = 0 := by
      simpa only [AlgHom.comp_apply, hx₀, map_zero, Quotient.mkₐ_eq_mk] using AlgHom.congr_fun ha x
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact Quotient.eq_zero_iff_mem.mp hzero
  have hN₂ : N ^ 2 ≤ RingHom.ker a.toRingHom := by
    calc
      N ^ 2 ≤ (J ^ 2).comap a.toRingHom := (pow_right_mono hN 2).trans (le_comap_pow _ _)
      _ = RingHom.ker a.toRingHom := by rw [hJ, RingHom.ker_eq_comap_bot]
  let l := Quotient.liftₐ (N ^ 2) a (fun _ hx ↦ hN₂ hx)
  have hlcomp : l.comp (Quotient.mkₐ R (N ^ 2)) = a := Quotient.liftₐ_comp _ _ _
  have hpcomp : p.kerSquareLift.comp (Quotient.mkₐ R (N ^ 2)) = p := by
    ext x
    rw [AlgHom.comp_apply, Quotient.mkₐ_eq_mk, AlgHom.kerSquareLift_mk]
  have hl : (Quotient.mkₐ R J).comp l = f₀.comp p.kerSquareLift := by
    apply Quotient.algHom_ext
    rw [AlgHom.comp_assoc, hlcomp, AlgHom.comp_assoc, hpcomp]
    exact ha
  exact ⟨l.comp g, by rw [← AlgHom.comp_assoc, hl, AlgHom.comp_assoc, hpg, hf₀]⟩

/-- A map to a discrete quotient by a nilpotent ideal that kills a power of `K` admits a
lift that also kills a power of `K`. -/
theorem exists_lift (h : AdicFormallySmooth (R := R) K) (J : Ideal C) (hJ : IsNilpotent J)
    (f : S →ₐ[R] C ⧸ J) (hf : ∃ m : ℕ, K ^ m ≤ RingHom.ker f.toRingHom) :
    ∃ g : S →ₐ[R] C, (Quotient.mkₐ R J).comp g = f ∧
      ∃ m : ℕ, K ^ m ≤ RingHom.ker g.toRingHom := by
  revert f
  revert ‹Algebra R C›
  apply Ideal.IsNilpotent.induction_on J hJ
  · intro B _ L hL _ f hf
    obtain ⟨m, hm⟩ := hf
    obtain ⟨g, hg⟩ := h.exists_lift_of_sq_eq_bot L hL f ⟨m, hm⟩
    have hmap : (K ^ m).map g.toRingHom ≤ L := map_le_iff_le_comap.mpr fun x hx ↦ by
      have hx₀ : ((Quotient.mkₐ R L).comp g) x = 0 := (AlgHom.congr_fun hg x).trans (hm hx)
      rw [AlgHom.comp_apply, Quotient.mkₐ_eq_mk] at hx₀
      exact Ideal.mem_comap.mpr (Quotient.eq_zero_iff_mem.mp hx₀)
    refine ⟨g, hg, ⟨m * 2, (map_eq_bot_iff_le_ker _).mp ?_⟩⟩
    rw [pow_mul, Ideal.map_pow]
    exact le_bot_iff.mp ((pow_right_mono hmap 2).trans hL.le)
  · intro B _ I L hIL ihI ihL _ f hf
    let e : ((B ⧸ I) ⧸ L.map (Ideal.Quotient.mk I)) ≃ₐ[R] B ⧸ L :=
      DoubleQuot.quotQuotEquivQuotOfLEₐ R hIL
    have hf' : ∃ m : ℕ, K ^ m ≤ RingHom.ker (e.symm.toAlgHom.comp f).toRingHom := by
      obtain ⟨m, hm⟩ := hf
      exact ⟨m, hm.trans (RingHom.ker_equiv_comp f.toRingHom e.symm.toRingEquiv).ge⟩
    obtain ⟨g, hg, hgK⟩ := ihL (e.symm.toAlgHom.comp f) hf'
    obtain ⟨l, hl, hlK⟩ := ihI g hgK
    have he : e.toAlgHom.comp (Quotient.mkₐ R (L.map (Ideal.Quotient.mk I))) =
        Quotient.factorₐ R hIL := DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ R hIL
    refine ⟨l, ?_, hlK⟩
    calc
      (Quotient.mkₐ R L).comp l = (Quotient.factorₐ R hIL).comp g := by
        rw [← hl, ← AlgHom.comp_assoc, Quotient.factorₐ_comp_mk]
      _ = f := e.comp_lift_eq he hg

/-- A map that kills a power of `K` lifts along a surjection with nilpotent kernel and the lift
also kills a power of `K`. This is the surjection form of Stacks Project, Definition 15.38.3. -/
theorem exists_lift_of_surjective (h : AdicFormallySmooth (R := R) K)
    (q : C →ₐ[R] D) (hq : Function.Surjective q) (hker : IsNilpotent (RingHom.ker q.toRingHom))
    (f : S →ₐ[R] D) (hf : ∃ m : ℕ, K ^ m ≤ RingHom.ker f.toRingHom) :
    ∃ g : S →ₐ[R] C, q.comp g = f ∧ ∃ m : ℕ, K ^ m ≤ RingHom.ker g.toRingHom := by
  obtain ⟨m, hm⟩ := hf
  let e : (C ⧸ RingHom.ker q.toRingHom) ≃ₐ[R] D := Ideal.quotientKerAlgEquivOfSurjective hq
  have hf' : K ^ m ≤ RingHom.ker (e.symm.toAlgHom.comp f).toRingHom :=
    hm.trans (RingHom.ker_equiv_comp f.toRingHom e.symm.toRingEquiv).ge
  obtain ⟨g, hg, hgK⟩ := h.exists_lift _ hker (e.symm.toAlgHom.comp f) ⟨m, hf'⟩
  have he : e.toAlgHom.comp (Quotient.mkₐ R (RingHom.ker q.toRingHom)) = q :=
    AlgHom.ext (Ideal.quotientKerAlgEquivOfSurjective_mk hq)
  exact ⟨g, e.comp_lift_eq he hg, hgK⟩

/-- Lift a compatible pair of maps to two quotients through a nilpotent extension of their
fiber product, provided both maps kill powers of `K`. -/
theorem exists_lift_of_quotient_pair (h : AdicFormallySmooth (R := R) K)
    {A B L : Ideal C} (hLA : L ≤ A) (hLB : L ≤ B) (hL : ∃ t : ℕ, (A ⊓ B) ^ t ≤ L)
    (g : S →ₐ[R] C ⧸ A) (f : S →ₐ[R] C ⧸ B)
    (hcomp : (Quotient.factorₐ R le_sup_left).comp g = (Quotient.factorₐ R le_sup_right).comp f)
    (hg : ∃ m : ℕ, K ^ m ≤ RingHom.ker g.toRingHom)
    (hf : ∃ m : ℕ, K ^ m ≤ RingHom.ker f.toRingHom) :
    ∃ l : S →ₐ[R] C ⧸ L, (Quotient.factorₐ R hLA).comp l = g ∧
      (Quotient.factorₐ R hLB).comp l = f ∧ ∃ m : ℕ, K ^ m ≤ RingHom.ker l.toRingHom := by
  let p := (Quotient.factorₐ R (le_sup_left : A ≤ A ⊔ B)).comp (AlgHom.fst R (C ⧸ A) (C ⧸ B))
  let q := (Quotient.factorₐ R (le_sup_right : B ≤ A ⊔ B)).comp (AlgHom.snd R (C ⧸ A) (C ⧸ B))
  have hmem (z : (C ⧸ A) × (C ⧸ B)) : z ∈ AlgHom.equalizer p q ↔
      Quotient.factorₐ R le_sup_left z.1 = Quotient.factorₐ R le_sup_right z.2 := by
    simp only [p, q, AlgHom.mem_equalizer, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply]
  let a : C ⧸ L →ₐ[R] AlgHom.equalizer p q :=
    ((Quotient.factorₐ R hLA).prod (Quotient.factorₐ R hLB)).codRestrict _
      (Ideal.Quotient.mk_surjective.forall.mpr fun x ↦
        (hmem _).mpr (by simp only [AlgHom.prod_apply, Quotient.factorₐ_apply_mk]))
  have ha_apply (z : C ⧸ L) :
      (a z).val = (Quotient.factorₐ R hLA z, Quotient.factorₐ R hLB z) := by
    rw [AlgHom.coe_codRestrict, AlgHom.prod_apply]
  have ha : Function.Surjective a := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : x - y ∈ A ⊔ B := Ideal.Quotient.eq.mp (by
      simpa only [Quotient.factorₐ_apply_mk] using (hmem _).mp hxy)
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hsub
    refine ⟨Ideal.Quotient.mk _ (x - i), Subtype.ext ?_⟩
    simp only [ha_apply, Quotient.factorₐ_apply_mk]
    refine Prod.ext (Ideal.Quotient.eq.mpr ?_) (Ideal.Quotient.eq.mpr ?_)
    · simpa only [sub_sub_cancel_left] using A.neg_mem hi
    · have heq : x - i - y = j := by linear_combination -hij
      rwa [heq]
  have hker : RingHom.ker a.toRingHom ≤ (A ⊓ B).map (Ideal.Quotient.mk L) := by
    refine Ideal.Quotient.mk_surjective.forall.mpr fun x hx ↦ ?_
    have hz := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ha_apply, Quotient.factorₐ_apply_mk,
      Subalgebra.coe_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hz
    exact mem_map_of_mem _ ⟨Quotient.eq_zero_iff_mem.mp hz.1, Quotient.eq_zero_iff_mem.mp hz.2⟩
  let b : S →ₐ[R] AlgHom.equalizer p q :=
    (g.prod f).codRestrict _ fun x ↦ (hmem _).mpr (by
      simpa only [AlgHom.prod_apply, AlgHom.comp_apply] using AlgHom.congr_fun hcomp x)
  have hb_apply (x : S) : (b x).val = (g x, f x) := by
    rw [AlgHom.coe_codRestrict, AlgHom.prod_apply]
  obtain ⟨m, hm⟩ := hg
  obtain ⟨n, hn⟩ := hf
  have hb : K ^ max m n ≤ RingHom.ker b.toRingHom := fun x hx ↦ by
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Subtype.ext_iff, hb_apply, Subalgebra.coe_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨hm (pow_le_pow_right (le_max_left _ _) hx), hn (pow_le_pow_right (le_max_right _ _) hx)⟩
  have hnil : IsNilpotent (RingHom.ker a.toRingHom) := by
    refine hL.imp fun t ht ↦ le_bot_iff.mp ((pow_right_mono hker t).trans ?_)
    rwa [← Ideal.map_pow, map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨l, hl, hl'⟩ := h.exists_lift_of_surjective a ha hnil b ⟨_, hb⟩
  have hpair (x : S) := congrArg Subtype.val (AlgHom.congr_fun hl x)
  simp only [AlgHom.comp_apply, ha_apply, hb_apply] at hpair
  exact ⟨l, AlgHom.ext fun x ↦ congrArg Prod.fst (hpair x),
    AlgHom.ext fun x ↦ congrArg Prod.snd (hpair x), hl'⟩

/-- Construct compatible lifts to the powers of `H` if `H` contains a power of `J`. -/
theorem exists_compatible_lifts (h : AdicFormallySmooth (R := R) K)
    {H J : Ideal C} (hJH : ∃ t : ℕ, J ^ t ≤ H) (f : S →ₐ[R] C ⧸ J)
    (hf : ∀ n : ℕ, ∃ m : ℕ, K ^ m ≤ RingHom.ker
      ((Quotient.factorₐ R (le_sup_right : J ≤ H ^ n ⊔ J)).comp f).toRingHom) :
    ∃ g : (n : ℕ) → S →ₐ[R] C ⧸ H ^ n,
      (∀ {a b : ℕ} (hab : a ≤ b),
        (Quotient.factorₐ R (pow_le_pow_right hab)).comp (g b) = g a) ∧
      ∀ n, (Quotient.factorₐ R (le_sup_left : H ^ n ≤ H ^ n ⊔ J)).comp (g n) =
        (Quotient.factorₐ R le_sup_right).comp f ∧
        ∃ m : ℕ, K ^ m ≤ RingHom.ker (g n).toRingHom := by
  let L (n : ℕ) := {g : S →ₐ[R] C ⧸ H ^ n //
    (Quotient.factorₐ R (le_sup_left : H ^ n ≤ H ^ n ⊔ J)).comp g =
      (Quotient.factorₐ R le_sup_right).comp f ∧ ∃ m : ℕ, K ^ m ≤ RingHom.ker g.toRingHom}
  have : Subsingleton (C ⧸ H ^ 0) := by simp
  have : Subsingleton (C ⧸ (H ^ 0 ⊔ J)) := by simp
  have start : L 0 := ⟨default, Subsingleton.elim _ _, ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  have step (n : ℕ) (g : L n) : ∃ l : L (n + 1),
      (Quotient.factorₐ R (pow_le_pow_right n.le_succ)).comp l.val = g.val := by
    have hpow : H ^ (n + 1) ≤ H ^ n := pow_le_pow_right n.le_succ
    have hs : H ^ n ⊔ J ≤ H ^ n ⊔ (H ^ (n + 1) ⊔ J) :=
      sup_le le_sup_left (le_sup_right.trans le_sup_right)
    have hcomp := congrArg ((Quotient.factorₐ R hs).comp) g.property.1
    have hnil : ∃ t : ℕ, (H ^ n ⊓ (H ^ (n + 1) ⊔ J)) ^ t ≤ H ^ (n + 1) := by
      cases n with
      | zero =>
        obtain ⟨t, ht⟩ := hJH
        refine ⟨1 + t, ?_⟩
        simpa only [zero_add, pow_zero, pow_one, one_eq_top, top_inf_eq] using
          (sup_pow_add_le_pow_sup_pow (I := H) (J := J) (n := 1) (m := t)).trans
            (sup_le (pow_one H).le ht)
      | succ n =>
        refine ⟨2, (pow_right_mono inf_le_left 2).trans ?_⟩
        rw [← pow_mul]
        exact pow_le_pow_right (by omega)
    obtain ⟨l, hl, hred, hkill⟩ := h.exists_lift_of_quotient_pair hpow le_sup_left hnil g.val
      ((Quotient.factorₐ R le_sup_right).comp f)
      (by simpa only [← AlgHom.comp_assoc, Quotient.factorₐ_comp] using hcomp)
      g.property.2 (hf (n + 1))
    exact ⟨⟨l, hred, hkill⟩, hl⟩
  let levels : (n : ℕ) → L n := Nat.rec start fun n g ↦ (step n g).choose
  refine ⟨fun n ↦ (levels n).val, ?_, fun n ↦ (levels n).property⟩
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs := (step b (levels b)).choose_spec
    rw [← Quotient.factorₐ_comp R (pow_le_pow_right b.le_succ)
      (pow_le_pow_right hab), AlgHom.comp_assoc, hs, ih]

/-- A continuous map into the quotient of an `I`-adically complete test ring by a closed ideal
`J` lifts continuously if a power of `J` lies in `I`. The infimum equality expresses closedness.
See the Stacks Project, Lemma 15.38.5 (07NJ). -/
@[stacks 07NJ]
theorem exists_lift_adic (h : AdicFormallySmooth (R := R) K)
    (I J : Ideal C) [IsAdicComplete I C] (hJ : (⨅ n : ℕ, I ^ n ⊔ J) = J)
    (hJI : ∃ t : ℕ, J ^ t ≤ I) (f : S →ₐ[R] C ⧸ J)
    (hf : ∀ n : ℕ, ∃ m : ℕ, K ^ m ≤ RingHom.ker
      ((Quotient.factorₐ R (le_sup_right : J ≤ I ^ n ⊔ J)).comp f).toRingHom) :
    ∃ g : S →ₐ[R] C, (Quotient.mkₐ R J).comp g = f ∧
      ∀ n : ℕ, ∃ m : ℕ, K ^ m ≤ (I ^ n).comap g.toRingHom := by
  obtain ⟨levels, compat, hlevels⟩ := h.exists_compatible_lifts hJI f hf
  let g := IsAdicComplete.liftAlgHom I levels compat
  have hred (n : ℕ) (x : S) : Ideal.Quotient.mk (I ^ n) (g x) = levels n x :=
    IsAdicComplete.mk_liftAlgHom I _ compat n x
  refine ⟨g, AlgHom.ext fun x ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f x)
    rw [AlgHom.comp_apply, Quotient.mkₐ_eq_mk, ← hy, Ideal.Quotient.eq, ← hJ]
    refine Ideal.mem_iInf.mpr fun n ↦ Ideal.Quotient.eq.mp ?_
    simpa only [AlgHom.comp_apply, ← hred n x, ← hy, Quotient.factorₐ_apply_mk]
      using AlgHom.congr_fun (hlevels n).1 x
  · obtain ⟨m, hm⟩ := (hlevels n).2
    exact ⟨m, fun x hx ↦ Ideal.mem_comap.mpr
      (Quotient.eq_zero_iff_mem.mp ((hred n x).trans (hm hx)))⟩

end AdicFormallySmooth
end Algebra
end TauCeti
