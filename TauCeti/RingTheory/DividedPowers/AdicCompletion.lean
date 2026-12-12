/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.SubDPIdeal
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Divided powers on an adic completion

Let `γ` be divided powers on an ideal `I` of a commutative ring, and let `J` be a finitely
generated sub-divided-power ideal. The extended ideal in the ordinary `J`-adic completion
carries divided powers obtained by applying `γ` to representatives modulo `J^e`.
The sub-divided-power condition makes these operations independent of representatives.

This construction applies to completing a divided-power thickening along the ideal of its
base, in particular the principal Fontaine envelope along `(p)`. It uses ordinary adic
completion and imposes no torsion-freeness assumption.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.2.
* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, §3.
-/

public section

open AdicCompletion Ideal

namespace DividedPowers

variable {R : Type*} [CommRing R] {I J : Ideal R} (γ : DividedPowers I)
  (hJ : γ.IsSubDPIdeal J) (hfg : J.FG)

private noncomputable def representative (x : I.map (algebraMap R (AdicCompletion J R)))
    (e : ℕ) : R :=
  (AdicCompletion.exists_mem_mk_eq_evalₐ x.property e).choose

private theorem representative_mem (x : I.map (algebraMap R (AdicCompletion J R))) (e : ℕ) :
    representative x e ∈ I :=
  (AdicCompletion.exists_mem_mk_eq_evalₐ x.property e).choose_spec.1

private theorem mk_representative (x : I.map (algebraMap R (AdicCompletion J R))) (e : ℕ) :
    Ideal.Quotient.mk (J ^ e) (representative x e) = evalₐ J e x :=
  (AdicCompletion.exists_mem_mk_eq_evalₐ x.property e).choose_spec.2

private theorem representative_sub_mem (x : I.map (algebraMap R (AdicCompletion J R)))
    {e f : ℕ} (hef : e ≤ f) : representative x e - representative x f ∈ J ^ e := by
  apply Ideal.Quotient.eq.mp
  rw [mk_representative, ← evalₐ_eq_mk_of_le hef (mk_representative x f).symm]

private noncomputable def dpowSequence
    (x : I.map (algebraMap R (AdicCompletion J R))) (n : ℕ) : AdicCauchySequence J R :=
  ⟨fun e ↦ γ.dpow n (representative x e), fun hef ↦ by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
      hJ.dpow_sub_mem_pow (representative_mem x _) (representative_mem x _)
        (representative_sub_mem x hef) n⟩

open scoped Classical in
private noncomputable def completedDpow (n : ℕ) (x : AdicCompletion J R) : AdicCompletion J R :=
  if hx : x ∈ I.map (algebraMap R (AdicCompletion J R)) then
    AdicCompletion.mk J R (dpowSequence γ hJ ⟨x, hx⟩ n) else 0

private theorem evalₐ_completedDpow {x : AdicCompletion J R}
    (hx : x ∈ I.map (algebraMap R (AdicCompletion J R))) {e : ℕ} {a : R} (ha : a ∈ I)
    (hax : evalₐ J e x = Ideal.Quotient.mk (J ^ e) a) (n : ℕ) :
    evalₐ J e (completedDpow γ hJ n x) = Ideal.Quotient.mk (J ^ e) (γ.dpow n a) := by
  classical
  rw [completedDpow, dite_eq_left hx, evalₐ_mk]
  apply Ideal.Quotient.eq.mpr
  exact hJ.dpow_sub_mem_pow (representative_mem ⟨x, hx⟩ e) ha
    (Ideal.Quotient.eq.mp ((mk_representative ⟨x, hx⟩ e).trans hax)) n

private theorem ext_completedDpow {x u v : AdicCompletion J R}
    (hx : x ∈ I.map (algebraMap R (AdicCompletion J R)))
    (h : ∀ (e : ℕ) (a : R), a ∈ I → evalₐ J e x = Ideal.Quotient.mk (J ^ e) a →
      (∀ n, evalₐ J e (completedDpow γ hJ n x) =
        Ideal.Quotient.mk (J ^ e) (γ.dpow n a)) →
      evalₐ J e u = evalₐ J e v) : u = v := by
  apply ext_evalₐ
  intro e
  obtain ⟨a, ha, hax⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ hx e
  exact h e a ha hax.symm (evalₐ_completedDpow γ hJ hx ha hax.symm)

include hfg in
private theorem completedDpow_mem {x : AdicCompletion J R}
    (hx : x ∈ I.map (algebraMap R (AdicCompletion J R))) {n : ℕ} (hn : n ≠ 0) :
    completedDpow γ hJ n x ∈ I.map (algebraMap R (AdicCompletion J R)) := by
  obtain ⟨a, ha, hax⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ hx 1
  have heq := evalₐ_completedDpow γ hJ hx ha hax.symm n
  have hd : completedDpow γ hJ n x - algebraMap R _ (γ.dpow n a) ∈
      RingHom.ker (evalₐ J 1 : AdicCompletion J R →+* R ⧸ J ^ 1) := by
    rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, (evalₐ J 1).commutes,
      Ideal.Quotient.algebraMap_eq, heq, sub_self]
  rw [ker_evalₐ_eq_map_pow hfg, pow_one] at hd
  simpa only [sub_add_cancel] using
    add_mem (Ideal.map_mono hJ.isSubideal hd) (Ideal.mem_map_of_mem _ (γ.dpow_mem hn ha))

/-- Divided powers on the extended ideal of a completion along a finitely generated
sub-divided-power ideal. The operations are determined by their reductions modulo powers
of the completion ideal. -/
noncomputable def adicCompletion : DividedPowers (I.map (algebraMap R (AdicCompletion J R))) where
  dpow := completedDpow γ hJ
  dpow_null hx := by simp only [completedDpow, dite_eq_right hx]
  dpow_zero {x} hx := by
    apply ext_completedDpow γ hJ hx
    intro e a ha _ hdp
    rw [hdp, γ.dpow_zero ha, map_one, map_one]
  dpow_one {x} hx := by
    apply ext_completedDpow γ hJ hx
    intro e a ha hax hdp
    rw [hdp, γ.dpow_one ha, ← hax]
  dpow_mem hn hx := completedDpow_mem γ hJ hfg hx hn
  dpow_add {n x y} hx hy := by
    apply ext_completedDpow γ hJ hx
    intro e a ha hax hdp
    obtain ⟨b, hb, hby⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ hy e
    rw [evalₐ_completedDpow γ hJ (add_mem hx hy) (add_mem ha hb)
      (by rw [map_add, map_add, hax, hby]), γ.dpow_add ha hb, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_mul, hdp, evalₐ_completedDpow γ hJ hy hb hby.symm]
  dpow_mul {n c x} hx := by
    apply ext_completedDpow γ hJ hx
    intro e a ha hax hdp
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ J e c)
    rw [evalₐ_completedDpow γ hJ (mul_mem_left _ _ hx) (mul_mem_left _ _ ha)
      (by rw [map_mul, map_mul, hb, hax]), γ.dpow_mul ha]
    simp only [map_mul, map_pow, hb, hdp]
  mul_dpow {m n x} hx := by
    apply ext_completedDpow γ hJ hx
    intro e a ha _ hdp
    simp only [map_mul, map_natCast, hdp]
    simpa only [map_mul, map_natCast] using congrArg (Ideal.Quotient.mk (J ^ e)) (γ.mul_dpow ha)
  dpow_comp {m n x} hn hx := by
    apply ext_completedDpow γ hJ hx
    intro e a ha _ hdp
    rw [evalₐ_completedDpow γ hJ (completedDpow_mem γ hJ hfg hx hn) (γ.dpow_mem hn ha) (hdp n),
      γ.dpow_comp hn ha]
    simp only [map_mul, map_natCast, hdp]

/-- Reduction of a completed divided power can be computed using any representative
in the original divided-power ideal. -/
theorem evalₐ_adicCompletion_dpow {x : AdicCompletion J R}
    (hx : x ∈ I.map (algebraMap R (AdicCompletion J R))) {e : ℕ} {a : R} (ha : a ∈ I)
    (hax : evalₐ J e x = Ideal.Quotient.mk (J ^ e) a) (n : ℕ) :
    evalₐ J e ((γ.adicCompletion hJ hfg).dpow n x) =
      Ideal.Quotient.mk (J ^ e) (γ.dpow n a) :=
  evalₐ_completedDpow γ hJ hx ha hax n

/-- The completed divided powers extend those of the original ring. -/
@[simp]
theorem adicCompletion_dpow_algebraMap {a : R} (ha : a ∈ I) (n : ℕ) :
    (γ.adicCompletion hJ hfg).dpow n (algebraMap R (AdicCompletion J R) a) =
      algebraMap R _ (γ.dpow n a) := by
  apply ext_evalₐ
  intro e
  rw [γ.evalₐ_adicCompletion_dpow hJ hfg (Ideal.mem_map_of_mem _ ha) ha
    (by rw [(evalₐ J e).commutes, Ideal.Quotient.algebraMap_eq]),
    (evalₐ J e).commutes, Ideal.Quotient.algebraMap_eq]

/-- The canonical map into the completion preserves divided powers. -/
theorem isDPMorphism_adicCompletion :
    γ.IsDPMorphism (γ.adicCompletion hJ hfg) (algebraMap R (AdicCompletion J R)) :=
  ⟨le_rfl, fun _a ha ↦ γ.adicCompletion_dpow_algebraMap hJ hfg ha _⟩

/-- Completed divided powers preserve congruences modulo each power of the extended
completion ideal. In particular no precision is lost, including in residue characteristic two. -/
theorem adicCompletion_dpow_sub_mem {x y : AdicCompletion J R}
    (hx : x ∈ I.map (algebraMap R (AdicCompletion J R)))
    (hy : y ∈ I.map (algebraMap R (AdicCompletion J R))) {e : ℕ}
    (hxy : x - y ∈ (J.map (algebraMap R (AdicCompletion J R))) ^ e) (n : ℕ) :
    (γ.adicCompletion hJ hfg).dpow n x - (γ.adicCompletion hJ hfg).dpow n y ∈
      (J.map (algebraMap R (AdicCompletion J R))) ^ e := by
  rw [← Ideal.map_pow, ← ker_evalₐ_eq_map_pow hfg, RingHom.mem_ker, RingHom.coe_coe, map_sub,
    sub_eq_zero] at hxy ⊢
  obtain ⟨a, ha, hax⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ hx e
  rw [γ.evalₐ_adicCompletion_dpow hJ hfg hx ha hax.symm,
    γ.evalₐ_adicCompletion_dpow hJ hfg hy ha (hxy ▸ hax.symm)]

open Topology Filter in
/-- Each completed divided power is continuous on the extended divided-power ideal
for the adic topology. -/
theorem continuous_adicCompletion_dpow [TopologicalSpace (AdicCompletion J R)]
    [IsTopologicalRing (AdicCompletion J R)]
    (hAdic : IsAdic (J.map (algebraMap R (AdicCompletion J R)))) (n : ℕ) :
    Continuous (fun x : I.map (algebraMap R (AdicCompletion J R)) ↦
      (γ.adicCompletion hJ hfg).dpow n x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, hAdic.hasBasis_nhds_zero.tendsto_right_iff]
  intro e _
  have hlim : Tendsto (fun y : I.map (algebraMap R (AdicCompletion J R)) ↦
      (y : AdicCompletion J R) - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using
      (continuous_subtypeVal.continuousAt (x := x)).sub_const (x : AdicCompletion J R)
  filter_upwards [(hAdic.hasBasis_nhds_zero.tendsto_right_iff.mp hlim) e trivial] with y hy
  exact γ.adicCompletion_dpow_sub_mem hJ hfg y.property x.property hy n

end DividedPowers
