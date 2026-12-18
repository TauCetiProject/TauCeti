/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Perfectoidization.Defs
import TauCeti.RingTheory.Perfectoid.Integral.Perfectoidization.Basic

/-!
# Perfectoidization preserves surjections

Suppose a ring `S` admits a universal map `i : S → C` to an integral perfectoid ring.
For a quotient `S → S/J`, perfectoidize `C/JC`. The resulting ring is universal under
`S/J` and the map from `C` is surjective by Bhatt–Scholze, Theorem 7.4.

This is the surjectivity step in the proof of Bhatt–Scholze, *Prisms and prismatic
cohomology*, Theorem 11.1. In that application `S` is finite and finitely presented over
a perfectoid ring. The map `i` itself need not be surjective.
-/

public section

namespace TauCeti.Perfectoid

universe u

variable {p : ℕ} [Fact p.Prime] {S B C D : Type u}
  [CommRing S] [CommRing B] [CommRing C] [CommRing D]
  [IsIntegralPerfectoid p C] [IsIntegralPerfectoid p D]
  {i : S →+* C} (hi : IsPerfectoidization.{u} p i)
  {q : S →+* B} (hq : Function.Surjective q)

include hi hq

/-- If `S` admits a perfectoidization, then every quotient of `S` admits a perfectoidization
which is a quotient of that of `S`. -/
theorem exists_perfectoidization_of_surjective :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsIntegralPerfectoid p D)
      (j : B →+* D) (f : C →+* D), f.comp i = j.comp q ∧ Function.Surjective f ∧
        IsPerfectoidization.{u} p j := by
  let I := (RingHom.ker q).map i
  obtain ⟨D, _, _, k, hk, hu⟩ := exists_surjective_perfectoidization.{u, u} p
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  set f := k.comp (Ideal.Quotient.mk I) with hf_def
  have hf : Function.Surjective f := hk.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q ≤ RingHom.ker (f.comp i) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, hf_def, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx), map_zero]
  let j := q.liftOfSurjective hq ⟨f.comp i, hker⟩
  have hj : j.comp q = f.comp i := q.liftOfSurjective_comp hq _
  refine ⟨D, _, inferInstance, j, f, hj.symm, hf, .of_existsUnique fun T _ _ a ↦ ?_⟩
  have hI : I ≤ RingHom.ker (hi.lift (a.comp q)) := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hi.lift_comp]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  let b := Ideal.Quotient.lift I (hi.lift (a.comp q)) fun _ hx ↦ RingHom.mem_ker.mp (hI hx)
  have hb : b.comp (Ideal.Quotient.mk I) = hi.lift (a.comp q) := Ideal.Quotient.lift_comp_mk ..
  refine ⟨hu.lift b, (RingHom.cancel_right hq).mp ?_, fun g hg ↦ hu.eq_lift ?_⟩
  · rw [RingHom.comp_assoc, hj, hf_def, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hu.lift_comp,
      hb, hi.lift_comp]
  · refine Ideal.Quotient.ringHom_ext ?_
    rw [hb, RingHom.comp_assoc, ← hf_def]
    refine hi.eq_lift ?_
    rw [RingHom.comp_assoc, ← hj, ← RingHom.comp_assoc, hg]

/-- **Surjectivity on perfectoidizations** in the proof of Bhatt–Scholze, Theorem 11.1.
Any map of integral perfectoid rings induced by a surjective ring homomorphism is surjective. -/
theorem surjective_perfectoidization_map {j : B →+* D} (hj : IsPerfectoidization.{u} p j)
    {f : C →+* D} (h : f.comp i = j.comp q) : Function.Surjective f := by
  obtain ⟨E, _, _, j', f', h', hf', hu⟩ := exists_perfectoidization_of_surjective hi hq
  have hab : (hu.lift j).comp (hj.lift j') = RingHom.id D := by
    refine hj.hom_ext ?_
    rw [RingHom.comp_assoc, hj.lift_comp, hu.lift_comp, RingHom.id_comp]
  have haf : (hu.lift j).comp f' = f := by
    refine hi.hom_ext ?_
    rw [RingHom.comp_assoc, h', ← RingHom.comp_assoc, hu.lift_comp, h]
  intro y
  obtain ⟨x, hx⟩ := hf' (hj.lift j' y)
  exact ⟨x, by rw [← haf, RingHom.comp_apply, hx]; exact RingHom.congr_fun hab y⟩

end TauCeti.Perfectoid
