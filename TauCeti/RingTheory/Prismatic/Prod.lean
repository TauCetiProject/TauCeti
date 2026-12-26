/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Prod
public import TauCeti.RingTheory.DeltaRing.Prod
public import TauCeti.RingTheory.Prismatic.Flat.Family
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Prod
import TauCeti.RingTheory.PicardGroup.Prod
import TauCeti.RingTheory.Prismatic.Bounded

/-!
# The product of two prisms

For prisms `(A, I)` and `(B, J)` over `p`, the product ring `A × B` with its coordinatewise
`δ`-structure and the ideal `I × J` is a prism `(A × B, I × J)`, and it is the product in the
category of prisms. It is bounded exactly when `(A, I)` and `(B, J)` are.

The projections of `A × B` onto its two factors are flat, and every proper ideal of `A × B`
generates a proper ideal in one of the factors, so together they are faithfully flat. If `B` is not
zero, the projection to `(A, I)` alone is not faithfully flat.

## Main definitions

* `TauCeti.Prism.prod P Q`: the product of two prisms.
* `TauCeti.Prism.Hom.fst`, `TauCeti.Prism.Hom.snd`, `TauCeti.Prism.Hom.prod`: the projections and
  the map into a product.

## Main results

* `TauCeti.Prism.isBounded_prod_iff`: boundedness of a product.
* `TauCeti.Prism.Hom.isFlat_fst`, `TauCeti.Prism.Hom.isFlat_snd`: the projections are flat.
* `TauCeti.Prism.Hom.isFaithfullyFlat_fst_iff`, `TauCeti.Prism.Hom.isFaithfullyFlat_snd_iff`: a
  projection is faithfully flat exactly when the other factor is zero.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

public section

universe u

namespace TauCeti

namespace Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

section Prod

variable {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (P : Prism p A)
  (Q : Prism p B)

/-- The **product** `(A × B, I × J)` of two prisms `(A, I)` and `(B, J)`. -/
def prod : Prism p (A × B) where
  ideal := P.ideal.prod Q.ideal
  invertible := Ideal.invertible_prod _ _
  isDerivedComplete := (P.isDerivedComplete.idealProd Q.isDerivedComplete).of_le <|
    sup_le ((Ideal.span_singleton_le_iff_mem _).2
      ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩)
      (Ideal.prod_mono le_sup_right le_sup_right)
  natCast_mem_sup := by
    have hf : (RingHom.fst A B).comp (frobenius p (A × B)) =
        (frobenius p A).comp (RingHom.fst A B) := isDeltaMap_fst.comp_frobenius
    have hs : (RingHom.snd A B).comp (frobenius p (A × B)) =
        (frobenius p B).comp (RingHom.snd A B) := isDeltaMap_snd.comp_frobenius
    rw [Ideal.ideal_prod_eq (_ ⊔ _), Ideal.map_sup, Ideal.map_sup, Ideal.map_map, Ideal.map_map,
      hf, hs, ← Ideal.map_map, ← Ideal.map_map, Ideal.map_fst_prod, Ideal.map_snd_prod]
    exact ⟨P.natCast_mem_sup, Q.natCast_mem_sup⟩

/-- The ideal of the product of `(A, I)` and `(B, J)` is `I × J`. -/
@[simp]
theorem prod_ideal : (P.prod Q).ideal = P.ideal.prod Q.ideal :=
  (rfl)

variable {P Q}

/-- The product of two prisms is bounded exactly when both prisms are. -/
theorem isBounded_prod_iff : (P.prod Q).IsBounded ↔ P.IsBounded ∧ Q.IsBounded := by
  simp only [isBounded_iff_exists_forall_pow_mul_mem, prod_ideal, Ideal.mem_prod, Prod.forall,
    Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, Prod.fst_natCast, Prod.snd_natCast]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k, fun m x hx ↦ (hk m x 0 ⟨hx, by simp⟩).1⟩,
    ⟨k, fun m y hy ↦ (hk m 0 y ⟨by simp, hy⟩).2⟩⟩, fun ⟨⟨k, hk⟩, l, hl⟩ ↦ ⟨k + l, ?_⟩⟩
  refine fun m x y h ↦ ⟨?_, ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hk m x h.1)
  · rw [pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hl m y h.2)

/-- The product of two bounded prisms is bounded. -/
theorem IsBounded.prod (hP : P.IsBounded) (hQ : Q.IsBounded) : (P.prod Q).IsBounded :=
  isBounded_prod_iff.2 ⟨hP, hQ⟩

namespace Hom

variable (P Q)

/-- The projection of a product of prisms to the first factor. -/
def fst : Hom (P.prod Q) P where
  toRingHom := RingHom.fst A B
  isDeltaMap := isDeltaMap_fst
  map_ideal_le := by rw [prod_ideal, Ideal.map_fst_prod]

/-- The projection of a product of prisms to the second factor. -/
def snd : Hom (P.prod Q) Q where
  toRingHom := RingHom.snd A B
  isDeltaMap := isDeltaMap_snd
  map_ideal_le := by rw [prod_ideal, Ideal.map_snd_prod]

@[simp]
theorem fst_toRingHom : (fst P Q).toRingHom = RingHom.fst A B :=
  (rfl)

@[simp]
theorem snd_toRingHom : (snd P Q).toRingHom = RingHom.snd A B :=
  (rfl)

@[simp]
theorem fst_apply (x : A × B) : fst P Q x = x.1 :=
  (rfl)

@[simp]
theorem snd_apply (x : A × B) : snd P Q x = x.2 :=
  (rfl)

variable {P Q} {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C}

/-- The map of prisms into a product with given components. -/
protected def prod (f : Hom R P) (g : Hom R Q) : Hom R (P.prod Q) where
  toRingHom := f.toRingHom.prod g.toRingHom
  isDeltaMap := f.isDeltaMap.prod g.isDeltaMap
  map_ideal_le := Ideal.map_le_iff_le_comap.2 fun _ hx ↦ ⟨f.map_mem hx, g.map_mem hx⟩

@[simp]
theorem prod_toRingHom (f : Hom R P) (g : Hom R Q) :
    (f.prod g).toRingHom = f.toRingHom.prod g.toRingHom :=
  (rfl)

@[simp]
theorem prod_apply (f : Hom R P) (g : Hom R Q) (x : C) : f.prod g x = (f x, g x) :=
  (rfl)

@[simp]
theorem fst_comp_prod (f : Hom R P) (g : Hom R Q) : (fst P Q).comp (f.prod g) = f :=
  Hom.ext (by simp)

@[simp]
theorem snd_comp_prod (f : Hom R P) (g : Hom R Q) : (snd P Q).comp (f.prod g) = g :=
  Hom.ext (by simp)

/-- A map of prisms into a product is determined by its two components. -/
theorem prod_ext {f g : Hom R (P.prod Q)} (h₁ : (fst P Q).comp f = (fst P Q).comp g)
    (h₂ : (snd P Q).comp f = (snd P Q).comp g) : f = g := by
  refine Hom.ext (RingHom.ext fun x ↦ Prod.ext ?_ ?_)
  · simpa using congr($h₁ x)
  · simpa using congr($h₂ x)

end Hom

end Prod

namespace Hom

variable {A B : Type u} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (P : Prism p A)
  (Q : Prism p B)

/-- The first projection of a product of prisms is flat. -/
theorem isFlat_fst : (fst P Q).IsFlat := by
  refine isFlat_of_flat _ ?_
  let _ : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
  let _ : Algebra (A × B) B := (RingHom.snd A B).toAlgebra
  -- `A` is a retract of the free module `A × B`.
  exact Module.Flat.of_retract (M := A × B) (N := A)
    ⟨⟨fun a ↦ (a, 0), fun _ _ ↦ by simp⟩, fun r a ↦ Prod.ext rfl (mul_zero r.2).symm⟩
    (Algebra.linearMap (A × B) A) (LinearMap.ext fun _ ↦ rfl)

/-- The second projection of a product of prisms is flat. -/
theorem isFlat_snd : (snd P Q).IsFlat := by
  refine isFlat_of_flat _ ?_
  let _ : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
  let _ : Algebra (A × B) B := (RingHom.snd A B).toAlgebra
  -- `B` is a retract of the free module `A × B`.
  exact Module.Flat.of_retract (M := A × B) (N := B)
    ⟨⟨fun b ↦ (0, b), fun _ _ ↦ by simp⟩, fun r b ↦ Prod.ext (mul_zero r.1).symm rfl⟩
    (Algebra.linearMap (A × B) B) (LinearMap.ext fun _ ↦ rfl)

/-- The first projection of `(A × B, I × J)` is faithfully flat exactly when `B` is zero. -/
theorem isFaithfullyFlat_fst_iff : (fst P Q).IsFaithfullyFlat ↔ Subsingleton B := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isFaithfullyFlat_of_bijective _
    ⟨fun x y hxy ↦ Prod.ext hxy (Subsingleton.elim _ _), Prod.fst_surjective⟩⟩
  by_contra hB
  have := not_subsingleton_iff_nontrivial.1 hB
  -- The ideal `A × 0` is proper, but it generates the unit ideal of `A`.
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal ((⊤ : Ideal A).prod (⊥ : Ideal B))
    fun htop ↦ bot_ne_top (Ideal.prod_eq_top_iff.1 htop).2
  refine (isFaithfullyFlat_iff_forall_isMaximal.1 h).2 𝔪 h𝔪 (top_unique ?_)
  simpa using Ideal.map_mono (f := RingHom.fst A B) hle

/-- The second projection of `(A × B, I × J)` is faithfully flat exactly when `A` is zero. -/
theorem isFaithfullyFlat_snd_iff : (snd P Q).IsFaithfullyFlat ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isFaithfullyFlat_of_bijective _
    ⟨fun x y hxy ↦ Prod.ext (Subsingleton.elim _ _) hxy, Prod.snd_surjective⟩⟩
  by_contra hA
  have := not_subsingleton_iff_nontrivial.1 hA
  -- The ideal `0 × B` is proper, but it generates the unit ideal of `B`.
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal ((⊥ : Ideal A).prod (⊤ : Ideal B))
    fun htop ↦ bot_ne_top (Ideal.prod_eq_top_iff.1 htop).1
  refine (isFaithfullyFlat_iff_forall_isMaximal.1 h).2 𝔪 h𝔪 (top_unique ?_)
  simpa using Ideal.map_mono (f := RingHom.snd A B) hle

end Hom

end Prism

end TauCeti
