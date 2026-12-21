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
  let f := k.comp (Ideal.Quotient.mk I)
  have hI (x : S) (hx : x ∈ RingHom.ker q) : Ideal.Quotient.mk I (i x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx)
  let j := q.liftOfSurjective hq ⟨f.comp i, fun x hx ↦ by simp [f, hI x hx]⟩
  have hj (x : S) : j (q x) = k (i x) := q.liftOfSurjective_comp_apply hq _ x
  refine ⟨D, _, inferInstance, j, f, RingHom.ext fun x ↦ (hj x).symm,
    hk.comp Ideal.Quotient.mk_surjective, .of_existsUnique fun T _ _ a ↦ ?_⟩
  have hI' : I ≤ RingHom.ker (hi.lift (a.comp q)) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by simp [RingHom.mem_ker.mp hx]
  let b := Ideal.Quotient.lift I (hi.lift (a.comp q)) fun _ hx ↦ hI' hx
  have hb (y : C) : b (Ideal.Quotient.mk I y) = hi.lift (a.comp q) y := Ideal.Quotient.lift_mk ..
  refine ⟨hu.lift b, (RingHom.cancel_right hq).mp <| RingHom.ext fun x ↦ by simp [hj, hb],
    fun g hg ↦ hu.eq_lift <| Ideal.Quotient.ringHom_ext <| hi.hom_ext <| RingHom.ext fun x ↦ ?_⟩
  simp only [RingHom.ext_iff, RingHom.comp_apply] at hg
  simp [← hj, hg, hb]

/-- **Surjectivity on perfectoidizations** in the proof of Bhatt–Scholze, Theorem 11.1.
Any map of integral perfectoid rings induced by a surjective ring homomorphism is surjective. -/
theorem surjective_of_isPerfectoidization_of_comp_eq {j : B →+* D}
    (hj : IsPerfectoidization.{u} p j) {f : C →+* D} (h : f.comp i = j.comp q) :
    Function.Surjective f := by
  obtain ⟨E, _, _, j', f', h', hf', hu⟩ := exists_perfectoidization_of_surjective hi hq
  simp only [RingHom.ext_iff, RingHom.comp_apply] at h h'
  have haf : (hu.ringEquiv hj : E →+* D).comp f' = f := hi.hom_ext <| RingHom.ext fun x ↦ by
    simp [h, h']
  exact haf ▸ (hu.ringEquiv hj).surjective.comp hf'

end TauCeti.Perfectoid
