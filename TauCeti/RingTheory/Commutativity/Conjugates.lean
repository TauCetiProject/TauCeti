/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Commutativity.CartanBrauerHua
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Noncentral elements of a division ring have infinitely many conjugates

In a division ring `D`, every element `a` outside the center of `D` has infinitely many
conjugates `u * a * u⁻¹`, where `u` runs over the units of `D`.

## Main statements

* `TauCeti.infinite_conjugates_of_notMem_center`: an element outside the center of a division
  ring has infinitely many conjugates.

## Implementation notes

Suppose that the set `S` of conjugates of `a` is finite. The centralizer of `S` is a division
subring that every inner automorphism carries into itself, so by the Cartan–Brauer–Hua theorem
(`Subfield.cartan_brauer_hua`) it lies in the center. Two units that act in the same way on `S`
differ by a central factor, and there are only finitely many maps `S → S`. If `D` is finite,
it is commutative by `littleWedderburn`. If `D` is infinite, a pigeonhole argument shows that
the center is infinite, and a second pigeonhole argument on the elements `a + l`, with `l`
central, shows that `a` is central. Both cases contradict the choice of `a`.

## References

* R. Hazrat, M. Mahdavi-Hezavehi and M. Motiee, *Multiplicative groups of division rings*,
  arXiv:1302.0596v2, §1, p. 3: the theorem is Herstein's, as stated there.
-/

public section

open ConjAct MulAction

namespace TauCeti

variable {D : Type*} [DivisionRing D] {a : D}

/-- If `a` is not central, then every element that commutes with all conjugates of `a` is
central. -/
private theorem centralizer_orbit_subset_center (ha : a ∉ Subring.center D) :
    Set.centralizer (orbit (ConjAct Dˣ) a) ⊆ Subring.center D := by
  set O := orbit (ConjAct Dˣ) a
  let E : Subfield D :=
    { Subring.centralizer O with inv_mem' := fun _ hx => Set.inv_mem_centralizer₀ hx }
  -- The carrier of `E` is the centralizer of `O` by construction.
  have hmem : ∀ x, x ∈ E ↔ x ∈ Set.centralizer O := fun _ => Iff.rfl
  have hE : ∀ u : Dˣ, ∀ x ∈ E, (u : D) * x * (u⁻¹ : Dˣ) ∈ E := by
    intro u x hx
    rw [hmem] at hx ⊢
    rw [← ofConjAct_toConjAct u, ← units_smul_def]
    intro s hs
    -- Write `s = g • t` with `t = g⁻¹ • s` in `O`; `x` commutes with `t`.
    have ht := hx _ (mem_orbit_of_mem_orbit (toConjAct u)⁻¹ hs)
    rw [← smul_inv_smul (toConjAct u) s, ← smul_mul', ht, smul_mul']
  rcases E.cartan_brauer_hua hE with htop | hcenter
  · refine absurd (Subring.mem_center_iff.2 fun g => ?_) ha
    have hg : g ∈ Set.centralizer O := (hmem g).1 (htop ▸ Subfield.mem_top g)
    exact (hg a (mem_orbit_self a)).symm
  · exact fun x hx => hcenter ((hmem x).2 hx)

/-- If two units `u` and `v` act in the same way on the conjugates of a noncentral `a`, then
`v⁻¹ * u` is central. -/
private theorem val_inv_mul_mem_center (ha : a ∉ Subring.center D) {u v : Dˣ}
    (h : ∀ s ∈ orbit (ConjAct Dˣ) a, toConjAct u • s = toConjAct v • s) :
    ((v⁻¹ * u : Dˣ) : D) ∈ Subring.center D := by
  refine centralizer_orbit_subset_center ha fun s hs => ?_
  have hs' : toConjAct (v⁻¹ * u) • s = s := by
    rw [map_mul, map_inv, mul_smul, h s hs, inv_smul_smul]
  rw [units_smul_def, ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul] at hs'
  exact hs'.symm

/-- Let `F` be a map from the units of `D` to a finite type such that `F u = F v` makes
`v⁻¹ * u` central. Then every element of `D` is central. -/
private theorem mem_center_of_map_eq {β : Type*} [Finite β] (F : Dˣ → β)
    (hF : ∀ u v, F u = F v → ((v⁻¹ * u : Dˣ) : D) ∈ Subring.center D) (x : D) :
    x ∈ Subring.center D := by
  rcases finite_or_infinite Dˣ with hD | hD
  · -- A finite division ring is a field by `littleWedderburn`, with the multiplication of `D`.
    have : Finite D := Finite.of_surjective (fun o : Option Dˣ => o.elim 0 Units.val) fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      exacts [⟨none, rfl⟩, ⟨some (Units.mk0 y hy), rfl⟩]
    exact Subring.mem_center_iff.2 fun g => mul_comm g x
  -- The center is infinite: `u ↦ v⁻¹ * u` embeds an infinite fiber of `F` into it.
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber F
  obtain ⟨⟨v, hv⟩⟩ := hy.nonempty
  have : Infinite (Subring.center D) := Infinite.of_injective
    (fun u : F ⁻¹' {y} => (⟨_, hF u v ((Set.mem_singleton_iff.1 u.property).trans
      (Set.mem_singleton_iff.1 hv).symm)⟩ : Subring.center D))
    fun u w huw => Subtype.ext (mul_left_cancel (Units.ext (congrArg Subtype.val huw)))
  by_contra hx
  have hne : ∀ l : Subring.center D, x + l ≠ 0 := fun l h =>
    hx (eq_neg_of_add_eq_zero_left h ▸ neg_mem l.property)
  -- Two of the elements `x + l` with `l` central have the same image under `F`.
  obtain ⟨l, m, hlm, hG⟩ := Finite.exists_ne_map_eq_of_infinite fun l : Subring.center D =>
    F (Units.mk0 _ (hne l))
  have hc := hF _ _ hG
  set c := (((Units.mk0 _ (hne m))⁻¹ * Units.mk0 _ (hne l) : Dˣ) : D) with hc_def
  have h : x + l = (x + m) * c := by simp [hc_def, mul_inv_cancel_left₀ (hne m)]
  rcases eq_or_ne c 1 with hc₁ | hc₁
  · rw [hc₁, mul_one, add_right_inj] at h
    exact hlm (Subtype.ext h)
  -- From `x * (1 - c) = m * c - l` and `c ≠ 1`, the element `x` is a quotient of central ones.
  have h' : x * (1 - c) = m * c - l := by linear_combination (norm := noncomm_ring) h
  rw [← eq_div_iff (sub_ne_zero.2 hc₁.symm)] at h'
  have hZ : ∀ z ∈ Subring.center D, z ∈ Set.center D := fun z hz => by
    rwa [← Subring.coe_center, SetLike.mem_coe]
  apply hx
  rw [h', ← SetLike.mem_coe, Subring.coe_center]
  exact Set.div_mem_center (hZ _ (sub_mem (mul_mem m.property hc) l.property))
    (hZ _ (sub_mem (one_mem _) hc))

/-- **Herstein's theorem.** In a division ring, an element outside the center has infinitely
many conjugates `u * a * u⁻¹`. -/
theorem infinite_conjugates_of_notMem_center (ha : a ∉ Subring.center D) :
    {b : D | ∃ u : Dˣ, b = (u : D) * a * (u⁻¹ : Dˣ)}.Infinite := by
  -- The conjugates of `a` form the orbit `O` of `a` under conjugation by units.
  have hS : {b : D | ∃ u : Dˣ, b = (u : D) * a * (u⁻¹ : Dˣ)} = orbit (ConjAct Dˣ) a := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_orbit_iff, units_smul_def]
    exact ⟨fun ⟨u, hu⟩ => ⟨toConjAct u, by rw [ofConjAct_toConjAct, hu]⟩,
      fun ⟨g, hg⟩ => ⟨ofConjAct g, hg.symm⟩⟩
  rw [hS]
  intro hO
  have : Finite (orbit (ConjAct Dˣ) a) := hO.to_subtype
  -- `F u` is the map `O → O` given by conjugation by `u`.
  let F : Dˣ → orbit (ConjAct Dˣ) a → orbit (ConjAct Dˣ) a := fun u s =>
    ⟨toConjAct u • (s : D), mem_orbit_of_mem_orbit _ s.property⟩
  have hF : ∀ u v, F u = F v → ((v⁻¹ * u : Dˣ) : D) ∈ Subring.center D := fun u v h =>
    val_inv_mul_mem_center ha fun s hs => congrArg Subtype.val (congrFun h ⟨s, hs⟩)
  exact ha (mem_center_of_map_eq F hF a)

end TauCeti
