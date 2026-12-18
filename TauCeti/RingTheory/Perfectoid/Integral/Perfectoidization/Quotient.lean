/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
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
  {i : S →+* C} (hi : ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
    Function.Bijective fun g : C →+* T ↦ g.comp i)
  {q : S →+* B} (hq : Function.Surjective q)

include hi hq

/-- If `S` admits a perfectoidization, then every quotient of `S` admits a perfectoidization
which is a quotient of that of `S`. -/
theorem exists_perfectoidization_of_surjective :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsIntegralPerfectoid p D)
      (j : B →+* D) (f : C →+* D), f.comp i = j.comp q ∧ Function.Surjective f ∧
        ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
          Function.Bijective fun g : D →+* T ↦ g.comp j := by
  let I := (RingHom.ker q).map i
  obtain ⟨D, _, _, k, hk, hu⟩ :=
    exists_surjective_perfectoidization p (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let f := k.comp (Ideal.Quotient.mk I)
  have hf : Function.Surjective f := hk.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q ≤ RingHom.ker (f.comp i) := by
    intro x hx
    change k (Ideal.Quotient.mk I (i x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx), map_zero]
  let j := q.liftOfSurjective hq ⟨f.comp i, hker⟩
  have hj : j.comp q = f.comp i := q.liftOfSurjective_comp hq _
  refine ⟨D, _, inferInstance, j, f, hj.symm, hf, fun T _ _ ↦ ⟨?_, ?_⟩⟩
  · intro g g' h
    apply (RingHom.cancel_right hf).mp
    apply (hi T).injective
    change g.comp j = g'.comp j at h
    change g.comp (f.comp i) = g'.comp (f.comp i)
    rw [← hj, ← RingHom.comp_assoc, h,
      RingHom.comp_assoc]
  · intro a
    obtain ⟨b, hb⟩ := (hi T).surjective (a.comp q)
    change b.comp i = a.comp q at hb
    have hI : I ≤ RingHom.ker b := by
      unfold I
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hb]
      intro x hx
      exact show a (q x) = 0 by rw [RingHom.mem_ker.mp hx, map_zero]
    obtain ⟨g, hg⟩ := (hu T).surjective
      (Ideal.Quotient.lift I b fun _ hx ↦ RingHom.mem_ker.mp (hI hx))
    refine ⟨g, (RingHom.cancel_right hq).mp ?_⟩
    change (g.comp j).comp q = a.comp q
    rw [RingHom.comp_assoc, hj, ← RingHom.comp_assoc, ← hb]
    have hgf : g.comp f = b := by
      unfold f
      rw [← RingHom.comp_assoc, show g.comp k = _ from hg, Ideal.Quotient.lift_comp_mk]
    rw [hgf]

/-- **Surjectivity on perfectoidizations** in the proof of Bhatt–Scholze, Theorem 11.1.
Any map of integral perfectoid rings induced by a surjective ring homomorphism is surjective. -/
theorem surjective_perfectoidization_map {j : B →+* D}
    (hj : ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
      Function.Bijective fun g : D →+* T ↦ g.comp j)
    {f : C →+* D} (h : f.comp i = j.comp q) : Function.Surjective f := by
  obtain ⟨E, _, _, j', f', h', hf', hu⟩ := exists_perfectoidization_of_surjective hi hq
  obtain ⟨a, ha⟩ := (hu D).surjective j
  obtain ⟨b, hb⟩ := (hj E).surjective j'
  change a.comp j' = j at ha
  change b.comp j = j' at hb
  have hab : a.comp b = RingHom.id D := by
    apply (hj D).injective
    change (a.comp b).comp j = j
    rw [RingHom.comp_assoc, hb, ha]
  have haf : a.comp f' = f := by
    apply (hi D).injective
    change (a.comp f').comp i = f.comp i
    rw [RingHom.comp_assoc, h', ← RingHom.comp_assoc, ha, h]
  intro y
  obtain ⟨x, hx⟩ := hf' (b y)
  exact ⟨x, by rw [← haf, RingHom.comp_apply, hx]; exact RingHom.congr_fun hab y⟩

end TauCeti.Perfectoid
