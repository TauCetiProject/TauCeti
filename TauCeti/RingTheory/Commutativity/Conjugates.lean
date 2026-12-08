/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Commutativity.CartanBrauerHua
public import TauCeti.RingTheory.Commutativity.CenterFiniteIndex
public import Mathlib.GroupTheory.GroupAction.ConjAct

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
(`Subfield.cartan_brauer_hua`) it lies in the center. So a unit that fixes each element of `S`
is central, and the center of `Dˣ` contains the kernel of the action of `Dˣ` on the finite set
`S`. This kernel has finite index, so `D` is commutative by
`Subring.mem_center_of_finiteIndex`. This contradicts the choice of `a`.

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

/-- If a unit `u` fixes each conjugate of a noncentral `a`, then `u` is central. -/
private theorem val_mem_center (ha : a ∉ Subring.center D) {u : Dˣ}
    (h : ∀ s ∈ orbit (ConjAct Dˣ) a, toConjAct u • s = s) : (u : D) ∈ Subring.center D := by
  refine centralizer_orbit_subset_center ha fun s hs => ?_
  have hs' := h s hs
  rw [units_smul_def, ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul] at hs'
  exact hs'.symm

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
  -- `φ u` is the permutation of the conjugates of `a` given by conjugation by `u`. Its kernel
  -- has finite index and lies in the center of `Dˣ`.
  let φ : Dˣ →* Equiv.Perm (orbit (ConjAct Dˣ) a) :=
    (toPermHom (ConjAct Dˣ) (orbit (ConjAct Dˣ) a)).comp toConjAct.toMonoidHom
  have hker : φ.ker ≤ Subgroup.center Dˣ := fun u hu => by
    have hu' : (u : D) ∈ Subring.center D := val_mem_center ha fun s hs =>
      congrArg Subtype.val (Equiv.ext_iff.1 (MonoidHom.mem_ker.1 hu) ⟨s, hs⟩)
    rw [← SetLike.mem_coe, Subgroup.coe_center]
    refine Set.subset_center_units ?_
    rwa [Set.mem_preimage, ← Subring.coe_center, SetLike.mem_coe]
  have : (Subgroup.center Dˣ).FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact ha (Subring.mem_center_of_finiteIndex a)

end TauCeti
