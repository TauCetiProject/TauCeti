/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Quotient
import TauCeti.Algebra.Algebra.Hom.ZMod
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.LocalRing.CoefficientField

/-!
# Cohen subrings of complete local rings of mixed characteristic

Let `R` be a complete Noetherian local ring with residue field `k` of characteristic `p > 0`, and
suppose that `p` is a regular element of `R`. We construct a Cohen ring inside `R`: a subring `Λ`
which is a complete discrete valuation ring with uniformizer `p` and which maps onto `k`. It plays
the role that a coefficient field plays for complete local rings containing a field, and no
hypothesis is made on `k`, which need not be perfect.

The subring `Λ` is the intersection of a decreasing sequence of subrings `S₀ ⊇ S₁ ⊇ …` of `R`,
where `Sₙ` contains `pⁿ⁺¹ R` and maps onto `k`, and where its elements in the maximal ideal of `R`
lie in `p Sₙ + pⁿ⁺¹ R`. So `Sₙ / pⁿ⁺¹ R` is a Cohen ring of length `n + 1` in `R / pⁿ⁺¹ R`. For `S₀`
take the preimage of a coefficient field of `R / p R`. Given `Sₙ`, the kernel of `Sₙ / p Sₙ → k` has
square zero. Since `k` is formally smooth over `𝔽_p`, this map has a section, and `Sₙ₊₁` is the
preimage in `Sₙ` of the image of the section.

## Main results

* `TauCeti.exists_isDiscreteValuationRing_subring`: the existence of `Λ`.

## References

* [Stacks Project, Tag 0323](https://stacks.math.columbia.edu/tag/0323), for coefficient rings and
  Cohen rings, and [Tag 032A](https://stacks.math.columbia.edu/tag/032A), for the existence of
  coefficient rings.
* I. S. Cohen, *On the structure and ideal theory of complete local rings*,
  Trans. Amer. Math. Soc. 59 (1946), 54–106.
-/

public section

open IsLocalRing Ideal

namespace TauCeti

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A subring `S` of `R` which contains `pⁿ R`, maps onto the residue field of `R`, and whose
elements in the maximal ideal of `R` lie in `p S + pⁿ R`. -/
private structure IsCohenApprox (p n : ℕ) (S : Subring R) : Prop where
  pow_mul_mem (r : R) : (p : R) ^ n * r ∈ S
  exists_residue_eq (a : ResidueField R) : ∃ x ∈ S, residue R x = a
  exists_eq_add {x : R} (hx : x ∈ S) (hxm : x ∈ maximalIdeal R) :
    ∃ y ∈ S, ∃ r : R, x = p * y + (p : R) ^ n * r

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- In an approximation to a Cohen ring, the product of two elements of the maximal ideal of `R` is
a multiple of `p`. -/
private theorem IsCohenApprox.dvd_mul {n : ℕ} {S : Subring R} (h : IsCohenApprox p (n + 1) S)
    {x y : S} (hx : (x : R) ∈ maximalIdeal R) (hy : (y : R) ∈ maximalIdeal R) :
    (p : S) ∣ x * y := by
  obtain ⟨a, ha, r, hr⟩ := h.exists_eq_add x.property hx
  obtain ⟨b, -, s, hs⟩ := h.exists_eq_add y.property hy
  refine ⟨⟨a * y + (p : R) ^ (n + 1) * (r * b + (p : R) ^ n * r * s),
    add_mem (mul_mem ha y.property) (h.pow_mul_mem _)⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_natCast]
  linear_combination (y : R) * hr + (p : R) ^ (n + 1) * r * hs

/-- For an approximation `S` to a Cohen ring, the map from `S ⧸ p S` to the residue field of `R` has
a section, because its kernel has square zero and the residue field is formally smooth over the
prime field. -/
private theorem IsCohenApprox.exists_section (hp : (p : R) ∈ maximalIdeal R) {n : ℕ}
    {S : Subring R} (h : IsCohenApprox p (n + 1) S) :
    ∃ s : ResidueField R →+* S ⧸ span {(p : S)}, ∀ (a : ResidueField R) (x : S),
      s a = Ideal.Quotient.mk _ x → residue R x = a := by
  let I : Ideal S := span {(p : S)}
  let g : S ⧸ I →+* ResidueField R := Ideal.Quotient.lift I ((residue R).comp S.subtype) <| by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp hx
    simpa using Or.inl ((residue_eq_zero_iff _).mpr hp)
  have hg_mk (x : S) : g (Ideal.Quotient.mk I x) = residue R x := Ideal.Quotient.lift_mk ..
  have hg : Function.Surjective g := fun a ↦
    let ⟨x, hx, hxa⟩ := h.exists_residue_eq a
    ⟨Ideal.Quotient.mk I ⟨x, hx⟩, (hg_mk _).trans hxa⟩
  have hker : IsNilpotent (RingHom.ker g) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, sq (RingHom.ker g), eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.mem_ker, hg_mk, residue_eq_zero_iff] at hx hy
    rw [← map_mul, mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton.mpr (h.dvd_mul hx hy)
  have : CharP (ResidueField R) p := (charP_residueField_iff Fact.out).mpr hp
  have : CharP (S ⧸ I) p := CharP.quotient S p fun hu ↦ hp (by simpa using hu.map S.subtype)
  let : Algebra (ZMod p) (ResidueField R) := ZMod.algebra _ p
  let : Algebra (ZMod p) (S ⧸ I) := ZMod.algebra _ p
  let g' : S ⧸ I →ₐ[ZMod p] ResidueField R := RingHom.equivZModAlgHom p _ _ g
  have hg' (y : S ⧸ I) : g' y = g y := RingHom.equivZModAlgHom_apply_apply p g y
  have hsurj : Function.Surjective g' := fun a ↦ (hg a).imp fun y hy ↦ (hg' y).trans hy
  have hker' : IsNilpotent (RingHom.ker (g' : S ⧸ I →+* ResidueField R)) := by
    rwa [RingHom.coe_equivZModAlgHom_apply]
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ZMod p) _) g' hsurj hker'
  refine ⟨s.toRingHom, fun a x hx ↦ ?_⟩
  have hs : g (s a) = a := by
    rw [← hg', Algebra.FormallySmooth.liftOfSurjective_apply, AlgHom.id_apply]
  rw [← hg_mk, ← hx, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hs]

/-- An approximation to a Cohen ring modulo `pⁿ⁺¹` contains one modulo `pⁿ⁺²`, with the same image
in `R ⧸ pⁿ⁺¹ R`. -/
private theorem IsCohenApprox.exists_succ (hp : (p : R) ∈ maximalIdeal R) {n : ℕ} {S : Subring R}
    (h : IsCohenApprox p (n + 1) S) :
    ∃ T ≤ S, IsCohenApprox p (n + 2) T ∧
      ∀ x ∈ S, ∃ y ∈ T, ∃ r : R, x = y + (p : R) ^ (n + 1) * r := by
  obtain ⟨s, hs⟩ := h.exists_section hp
  let I : Ideal S := span {(p : S)}
  -- `T` consists of the elements of `S` whose class modulo `p S` lies in the image of the section.
  let T : Subring R := (s.range.comap (Ideal.Quotient.mk I)).map S.subtype
  have mem_T {x : R} (hx : x ∈ S) : x ∈ T ↔ ∃ a, s a = Ideal.Quotient.mk I ⟨x, hx⟩ := by
    have hxT : x ∈ T ↔ (⟨x, hx⟩ : S) ∈ T.comap S.subtype := by
      rw [Subring.mem_comap, Subring.subtype_apply]
    rw [hxT, Subring.comap_map_eq_self_of_injective S.subtype_injective, Subring.mem_comap,
      RingHom.mem_range]
  have hTS : T ≤ S := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have mul_mem_T {y : R} (hy : y ∈ S) : (p : R) * y ∈ T :=
    (mem_T (S.mul_mem (natCast_mem S p) hy)).mpr ⟨0, by
      rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_singleton.mpr ⟨⟨y, hy⟩, Subtype.ext <| by
        rw [Subring.coe_mul, Subring.coe_natCast]⟩⟩
  have hTres (a : ResidueField R) : ∃ x ∈ T, residue R x = a := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (s a)
    exact ⟨x, (mem_T x.property).mpr ⟨a, hx.symm⟩, hs a x hx.symm⟩
  have hST (x : R) (hx : x ∈ S) : ∃ y ∈ T, ∃ r : R, x = y + (p : R) ^ (n + 1) * r := by
    obtain ⟨y, hy, hyx⟩ := hTres (residue R x)
    obtain ⟨z, hz, r, hr⟩ := h.exists_eq_add (S.sub_mem hx (hTS hy)) <| by
      rw [← residue_eq_zero_iff, map_sub, hyx, sub_self]
    exact ⟨y + p * z, T.add_mem hy (mul_mem_T hz), r, by linear_combination hr⟩
  refine ⟨T, hTS, ⟨fun r ↦ ?_, hTres, fun {x} hx hxm ↦ ?_⟩, hST⟩
  · rw [pow_succ', mul_assoc]
    exact mul_mem_T (h.pow_mul_mem r)
  · obtain ⟨a, ha⟩ := (mem_T (hTS hx)).mp hx
    have ha0 : a = 0 := (hs a _ ha).symm.trans ((residue_eq_zero_iff _).mpr hxm)
    rw [ha0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨y, hy⟩ := mem_span_singleton.mp ha
    obtain ⟨z, hz, r, hr⟩ := hST y y.property
    have hxy : x = p * (y : R) := by
      simpa only [Subring.coe_mul, Subring.coe_natCast] using congrArg Subtype.val hy
    exact ⟨z, hz, r, by rw [hxy, hr]; ring⟩

/-- The preimage in `R` of a coefficient field of `R ⧸ p R` is an approximation to a Cohen ring
modulo `p`. -/
private theorem exists_isCohenApprox_one [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (hp : (p : R) ∈ maximalIdeal R) :
    ∃ S : Subring R, IsCohenApprox p 1 S := by
  let I : Ideal R := span {(p : R)}
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr <|
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (by simpa [I, span_le] using hp)
  have hmk : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ hmk
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ hmk
  have : IsAdicComplete (maximalIdeal (R ⧸ I)) (R ⧸ I) := .of_finite_of_isLocalRing R (R ⧸ I)
  have : CharP (R ⧸ I) p := CharP.quotient R p hp
  let : Algebra (ZMod p) (R ⧸ I) := ZMod.algebra _ p
  obtain ⟨s, hs⟩ := exists_residueFieldSection (ZMod p) (R ⧸ I)
  refine ⟨s.range.comap (Ideal.Quotient.mk I), fun r ↦ ⟨0, ?_⟩, fun a ↦ ?_, fun {x} hx hxm ↦ ?_⟩
  · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact mem_span_singleton.mpr (dvd_mul_right _ r)
  · obtain ⟨r, rfl⟩ := residue_surjective a
    obtain ⟨x, hx⟩ := hmk (s (residue _ (Ideal.Quotient.mk I r)))
    exact ⟨x, ⟨_, hx.symm⟩, (ResidueField.map (Ideal.Quotient.mk I)).injective <| by
      rw [ResidueField.map_residue, ResidueField.map_residue, hx, hs]⟩
  · obtain ⟨a, ha⟩ := hx
    have ha0 : a = 0 := by
      rw [← hs a, ha, residue_eq_zero_iff]
      exact map_nonunit _ _ hxm
    rw [ha0, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨r, hr⟩ := mem_span_singleton.mp ha
    exact ⟨0, zero_mem _, r, by simpa using hr⟩

variable (p) in
/-- A decreasing sequence of approximations to a Cohen ring, in which every element of `S n` agrees
with an element of `S (n + 1)` modulo `pⁿ⁺¹ R`. -/
private structure IsCohenTower (S : ℕ → Subring R) : Prop where
  approx (n : ℕ) : IsCohenApprox p (n + 1) (S n)
  antitone : Antitone S
  exists_eq_add (n : ℕ) (x : R) (hx : x ∈ S n) :
    ∃ y ∈ S (n + 1), ∃ r : R, x = y + (p : R) ^ (n + 1) * r

/-- Every complete Noetherian local ring of residue characteristic `p` contains a decreasing
sequence of approximations to a Cohen ring. -/
private theorem exists_isCohenTower [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (hp : (p : R) ∈ maximalIdeal R) :
    ∃ S : ℕ → Subring R, IsCohenTower p S := by
  obtain ⟨S₀, h₀⟩ := exists_isCohenApprox_one hp
  choose next hle hnext hlift using
    fun (n : ℕ) (S : {S : Subring R // IsCohenApprox p (n + 1) S}) ↦ S.property.exists_succ hp
  let F (n : ℕ) : {S : Subring R // IsCohenApprox p (n + 1) S} :=
    Nat.rec ⟨S₀, h₀⟩ (fun n S ↦ ⟨next n S, hnext n S⟩) n
  exact ⟨fun n ↦ (F n).val, fun n ↦ (F n).property, antitone_nat_of_succ_le fun n ↦ hle n (F n),
    fun n ↦ hlift n (F n)⟩

namespace IsCohenTower

variable {S : ℕ → Subring R}

omit [Fact p.Prime] in
/-- The intersection of the tower contains the `p`-adic limits of sequences `f` with `f n ∈ S n`. -/
private theorem mem_iInf_of_forall_dvd_sub (h : IsCohenTower p S) {f : ℕ → R}
    (hf : ∀ n, f n ∈ S n) {L : R} (hL : ∀ n, (p : R) ^ n ∣ f n - L) : L ∈ ⨅ n, S n := by
  refine Subring.mem_iInf.mpr fun n ↦ ?_
  obtain ⟨r, hr⟩ := hL (n + 1)
  rw [← sub_sub_cancel (f (n + 1)) L, hr]
  exact sub_mem (h.antitone n.le_succ (hf _)) ((h.approx n).pow_mul_mem r)

omit [Fact p.Prime] in
/-- In the intersection of the tower, every element of the maximal ideal of `R` is a multiple
of `p`. -/
private theorem dvd_of_mem_maximalIdeal (h : IsCohenTower p S) (hreg : IsRegular (p : R))
    (x : (⨅ n, S n : Subring R)) (hx : (x : R) ∈ maximalIdeal R) :
    (p : (⨅ n, S n : Subring R)) ∣ x := by
  have hx' (n : ℕ) : ∃ z ∈ S n, ∃ r : R, (x : R) = p * z + (p : R) ^ (n + 1) * r :=
    (h.approx n).exists_eq_add (Subring.mem_iInf.mp x.property n) hx
  obtain ⟨y, -, s, hs⟩ := hx' 0
  have hy : (x : R) = p * (y + s) := by rw [hs]; ring
  refine ⟨⟨y + s, Subring.mem_iInf.mpr fun n ↦ ?_⟩, Subtype.ext <| by
    rwa [Subring.coe_mul, Subring.coe_natCast]⟩
  obtain ⟨z, hz, r, hr⟩ := hx' (n + 1)
  have : y + s = z + (p : R) ^ (n + 1) * r := hreg.left <| by
    beta_reduce
    rw [← hy, hr]
    ring
  exact this ▸ add_mem (h.antitone n.le_succ hz) ((h.approx n).pow_mul_mem _)

omit [Fact p.Prime] in
/-- The intersection of the tower is `p`-saturated in `R`. -/
private theorem pow_dvd_of_pow_dvd_coe (h : IsCohenTower p S) (hp : (p : R) ∈ maximalIdeal R)
    (hreg : IsRegular (p : R)) (n : ℕ) (x : (⨅ n, S n : Subring R))
    (hx : (p : R) ^ n ∣ x) : (p : (⨅ n, S n : Subring R)) ^ n ∣ x :=
  pow_dvd_of_map_pow_dvd (Subring.subtype _) (by simpa using hreg)
    (fun a ha ↦ h.dvd_of_mem_maximalIdeal hreg a (mem_of_dvd _ (by simpa using ha) hp))
    (by simpa using hx)

omit [Fact p.Prime] in
/-- The intersection of the tower is `p`-adically complete. -/
private theorem isAdicComplete_iInf [IsAdicComplete (maximalIdeal R) R]
    (h : IsCohenTower p S) (hp : (p : R) ∈ maximalIdeal R) (hreg : IsRegular (p : R)) :
    IsAdicComplete (span {(p : (⨅ n, S n : Subring R))}) (⨅ n, S n : Subring R) := by
  have hcomp : IsAdicComplete (span {(p : R)}) R := .span_singleton_of_mem hp
  refine { toIsHausdorff := ?_, prec' := fun f hf ↦ ?_ }
  · exact IsHausdorff.span_singleton_iff_forall_pow_dvd.mpr fun x hx ↦ Subtype.ext <|
      IsHausdorff.eq_zero_of_forall_pow_dvd (p : R) fun n ↦ by
        simpa using map_dvd (Subring.subtype _) (hx n)
  · simp only [sModEq_span_singleton_pow_iff] at hf ⊢
    obtain ⟨L, hL⟩ := exists_forall_pow_dvd_sub (p : R) (fun n (_ : Unit) ↦ (f n : R)) fun n _ ↦ by
      simpa using map_dvd (Subring.subtype _) (dvd_sub_comm.mp (hf n.le_succ))
    have hL' (n : ℕ) : (p : R) ^ n ∣ f n - L () := dvd_sub_comm.mp (hL n ())
    exact ⟨⟨L (), h.mem_iInf_of_forall_dvd_sub (fun n ↦ Subring.mem_iInf.mp (f n).property n) hL'⟩,
      fun n ↦ h.pow_dvd_of_pow_dvd_coe hp hreg n _ (hL' n)⟩

omit [Fact p.Prime] in
/-- The intersection of the tower maps onto the residue field. -/
private theorem exists_residue_eq [IsAdicComplete (maximalIdeal R) R]
    (h : IsCohenTower p S) (hp : (p : R) ∈ maximalIdeal R) (a : ResidueField R) :
    ∃ x : (⨅ n, S n : Subring R), residue R x = a := by
  have hcomp : IsAdicComplete (span {(p : R)}) R := .span_singleton_of_mem hp
  obtain ⟨x, hx, rfl⟩ := (h.approx 0).exists_residue_eq a
  -- Correct `x` successively to a sequence `F n ∈ S n`, which converges `p`-adically.
  choose next hnext r hr using h.exists_eq_add
  let F (n : ℕ) : S n := Nat.rec ⟨x, hx⟩ (fun n y ↦ ⟨next n y y.property, hnext n y y.property⟩) n
  have hF (n : ℕ) : ∃ t : R, (F n).val = (F (n + 1)).val + (p : R) ^ (n + 1) * t :=
    ⟨r n _ (F n).property, hr n _ (F n).property⟩
  obtain ⟨L, hL⟩ := exists_forall_pow_dvd_sub (p : R) (fun n (_ : Unit) ↦ (F n).val) fun n _ ↦ by
    obtain ⟨t, ht⟩ := hF n
    exact ⟨-(p * t), by rw [ht]; ring⟩
  have hL' (n : ℕ) : (p : R) ^ n ∣ (F n).val - L () := dvd_sub_comm.mp (hL n ())
  refine ⟨⟨L (), h.mem_iInf_of_forall_dvd_sub (fun n ↦ (F n).property) hL'⟩, ?_⟩
  obtain ⟨t, ht⟩ := hL' 1
  obtain ⟨u, hu⟩ := hF 0
  -- The recursion defining `F` starts at `x`.
  have hF0 : (F 0).val = x := rfl
  rw [hF0] at hu
  have hLx : L () = x - p * (u + t) := by linear_combination -hu - ht
  have hp0 : residue R (p * (u + t)) = 0 := (residue_eq_zero_iff _).mpr (mul_mem_right _ _ hp)
  simp only [hLx, map_sub, hp0, sub_zero]

end IsCohenTower

/-- **Existence of Cohen subrings.** Let `R` be a complete Noetherian local ring whose maximal ideal
contains the prime number `p`, and suppose that `p` is a regular element of `R`. Then `R` has a
subring `Λ` which is a complete discrete valuation ring with maximal ideal generated by `p` and
which maps onto the residue field of `R`. The residue field may be imperfect, in which case `Λ` need
not be unique. -/
theorem exists_isDiscreteValuationRing_subring [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
    (hreg : IsRegular (p : R)) :
    ∃ (Λ : Subring R) (_ : IsDomain Λ) (_ : IsDiscreteValuationRing Λ),
      maximalIdeal Λ = span {(p : Λ)} ∧ IsAdicComplete (maximalIdeal Λ) Λ ∧
        ∀ a : ResidueField R, ∃ x : Λ, residue R x = a := by
  obtain ⟨S, hS⟩ := exists_isCohenTower hp
  let Λ : Subring R := ⨅ n, S n
  have hΛ : IsAdicComplete (span {(p : Λ)}) Λ := hS.isAdicComplete_iInf hp hreg
  have hres (a : ResidueField R) : ∃ x : Λ, residue R x = a := hS.exists_residue_eq hp a
  let I : Ideal Λ := span {(p : Λ)}
  have hker : RingHom.ker ((residue R).comp Λ.subtype) = I := by
    refine le_antisymm (fun x hx ↦ mem_span_singleton.mpr ?_) ?_
    · exact hS.dvd_of_mem_maximalIdeal hreg x ((residue_eq_zero_iff _).mp hx)
    · rw [span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa using (residue_eq_zero_iff _).mpr hp
  have hmax : I.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective _ hres
  have hregΛ : IsRegular (p : Λ) := isRegular_iff_mem_nonZeroDivisors.mpr <|
    mem_nonZeroDivisors_of_injective Λ.subtype_injective (by simpa using hreg.mem_nonZeroDivisors)
  let e : AdicCompletion I Λ ≃+* Λ := (AdicCompletion.ofAlgEquiv I).symm.toRingEquiv
  have := AdicCompletion.isDomain_of_isMaximal_span hregΛ
  have hdvr := AdicCompletion.isDiscreteValuationRing_of_isMaximal_span hregΛ
  have hdom : IsDomain Λ := e.symm.isDomain_iff.mpr ‹_›
  have : IsDiscreteValuationRing Λ :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hm : maximalIdeal Λ = I := (eq_maximalIdeal hmax).symm
  exact ⟨Λ, hdom, this, hm, hm ▸ hΛ, hres⟩

end TauCeti
