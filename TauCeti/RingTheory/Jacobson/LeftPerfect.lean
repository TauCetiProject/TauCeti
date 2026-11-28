/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Left perfect rings

A ring is left perfect if it is semilocal and its Jacobson radical is left T-nilpotent.
Semiprimary rings are left perfect, and left perfect rings are semiperfect. Left perfectness
descends to surjective images.

Among semilocal rings, left perfectness is equivalent to every nonzero left module having a
maximal submodule. In the forward direction the radical quotient of a nonzero module is nonzero
by Nakayama's lemma and semisimple by semilocality. In the reverse direction a maximal submodule
contains the radical multiple, so Nakayama's criterion detects left T-nilpotence.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Theorem P and §2.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Definition 23.18 and
  Corollaries 23.19 and 24.19.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed.,
  Theorem 28.4 (b) and (c).
-/

public section

open Function

universe u v

namespace TauCeti

/-- A ring is left perfect if its radical quotient is semisimple and its Jacobson radical is
left T-nilpotent, so every sequence in the radical has a vanishing initial product. -/
@[mk_iff] class IsLeftPerfectRing (R : Type*) [Ring R] : Prop extends IsSemilocalRing R where
  /-- The Jacobson radical is left T-nilpotent. -/
  isLeftTNilpotent_jacobson : IsLeftTNilpotent (Ring.jacobson R : Set R)

namespace IsLeftPerfectRing

variable {R S : Type*} [Ring R] [Ring S]

/-- A semiprimary ring is left perfect. In particular, every left Artinian ring is left perfect. -/
instance of_isSemiprimaryRing [IsSemiprimaryRing R] : IsLeftPerfectRing R where
  toIsSemilocalRing := inferInstance
  isLeftTNilpotent_jacobson := IsLeftTNilpotent.of_isNilpotent IsSemiprimaryRing.isNilpotent

/-- A right Artinian ring is left perfect. -/
theorem of_isArtinianRing_mulOpposite [IsArtinianRing Rᵐᵒᵖ] : IsLeftPerfectRing R :=
  have : IsSemiprimaryRing R := (isSemiprimaryRing_mulOpposite_iff R).mp inferInstance
  inferInstance

/-- A left perfect ring is semiperfect. -/
instance isSemiperfectRing [IsLeftPerfectRing R] : IsSemiperfectRing R :=
  IsSemiperfectRing.of_forall_isNilpotent_mem_jacobson R
    (fun _ hx ↦ IsLeftTNilpotent.isNilpotent isLeftTNilpotent_jacobson hx)

/-- A surjective image of a left perfect ring is left perfect. -/
theorem of_surjective [IsLeftPerfectRing R] (f : R →+* S) (hf : Surjective f) :
    IsLeftPerfectRing S := by
  refine { toIsSemilocalRing := IsSemilocalRing.of_surjective f hf
           isLeftTNilpotent_jacobson := ?_ }
  rw [← f.map_jacobson_of_surjective_of_isSemilocalRing hf, isLeftTNilpotent_iff]
  intro a ha
  choose b hb hba using fun i ↦ (Ideal.mem_map_iff_of_surjective f hf).mp (ha i)
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff.mp (isLeftTNilpotent_jacobson (R := R))) b hb
  refine ⟨n, ?_⟩
  simpa only [map_list_prod, List.map_map, Function.comp_def, hba, map_zero] using congrArg f hn

end IsLeftPerfectRing

variable {A : Type u} [Ring A]

/-- Every nonzero left module over a left perfect ring has a maximal proper submodule. -/
theorem IsLeftPerfectRing.exists_isCoatom [IsLeftPerfectRing A] (M : Type v)
    [AddCommGroup M] [Module A M] [Nontrivial M] : ∃ N : Submodule A M, IsCoatom N := by
  let J := Ring.jacobson A
  let L := J • (⊤ : Submodule A M)
  have hJ := IsLeftPerfectRing.isLeftTNilpotent_jacobson (R := A)
  have hL : L ≠ ⊤ := fun heq ↦ (not_subsingleton M) (hJ.subsingleton_of_smul_top_eq_top heq)
  have : IsSemisimpleModule A (M ⧸ L) := isSemisimpleModule_quotient_smul_top A J M
  have : Nontrivial (M ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL
  obtain ⟨N, hN, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule A (M ⧸ L))).resolve_left bot_ne_top
  exact ⟨N.comap L.mkQ, (Submodule.isCoatom_comap_iff L.mkQ_surjective).mpr hN⟩

/-- A ring is left perfect exactly when it is semilocal and every nonzero left module has a
maximal proper submodule. For the converse it suffices to test modules in the ring's universe. -/
theorem isLeftPerfectRing_iff_isSemilocalRing_and_forall_exists_isCoatom :
    IsLeftPerfectRing A ↔ IsSemilocalRing A ∧
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Nontrivial M],
        ∃ N : Submodule A M, IsCoatom N := by
  refine ⟨fun _ ↦ ⟨inferInstance, IsLeftPerfectRing.exists_isCoatom⟩, ?_⟩
  rintro ⟨hA, h⟩
  refine { toIsSemilocalRing := hA, isLeftTNilpotent_jacobson := ?_ }
  apply ((isLeftTNilpotent_tfae (Ring.jacobson A)).out 2 1).mp
  intro M _ _ hM
  by_contra hm
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hm
  obtain ⟨N, hN⟩ := h M
  have hle : Ring.jacobson A • (⊤ : Submodule A M) ≤ N :=
    (Ring.jacobson_smul_top_le A M).trans (sInf_le hN)
  exact hN.ne_top (top_le_iff.mp (hM ▸ hle))

end TauCeti
