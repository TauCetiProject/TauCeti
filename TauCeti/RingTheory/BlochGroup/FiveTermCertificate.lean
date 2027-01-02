/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import TauCeti.RingTheory.BlochGroup.PreBloch
import TauCeti.Algebra.Ring.Hom

/-!
# Finite certificates for the pre-Bloch relations

A certificate records a finite integer combination of the two families of relations in
Suslin's presentation on units. Its validity can be checked coefficient by coefficient in
the free abelian group, before taking any quotient. The range of evaluation is exactly
`preBlochRelations`, so two expressions represent the same class precisely when there is a
certificate for their difference. This gives no bound on the size of such a certificate.

Over a field the second family consists just of `[1]`. Over a general ring it includes every
unit whose complement is a nonunit. Transport on these certificates therefore requires a
condition on the ring map that transport on the reduced presentation does not require.

## References

* C. Weibel, *The K-book*, VI, Definition 5.1 and proof of Lemma 5.4(a).
* B. Mirzaii and F. Y. Mokari, *A Bloch-Wigner theorem over rings with many units II*,
  arXiv:1108.5452, §3.
-/

public section

noncomputable section

namespace TauCeti

open FreeAddCommGroup

namespace FiveTermCertificate

/-- The indices of the five-term relations. -/
abbrev Pair (A : Type*) [Ring A] := {p : A × A // IsFiveTermAdmissible p.1 p.2}

/-- The indices of the individual basis vectors killed in the presentation on units. -/
abbrev KilledUnit (A : Type*) [Ring A] := {u : Aˣ // ¬IsUnit (1 - (u : A))}

end FiveTermCertificate

/-- A finite integer combination of admissible pairs and killed units. -/
abbrev FiveTermCertificate (A : Type*) [Ring A] :=
  (FiveTermCertificate.Pair A →₀ ℤ) × (FiveTermCertificate.KilledUnit A →₀ ℤ)

namespace FiveTermCertificate

section Ring

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-! ### Change of rings -/

/-- Local homomorphisms, including field homomorphisms, preserve the killed units. -/
theorem not_isUnit_one_sub_map (f : A →+* B) [IsLocalHom f] (u : KilledUnit A) :
    ¬IsUnit (1 - f u.val) := by
  rw [← map_one f, ← map_sub, isUnit_map_iff]
  exact u.property

variable (f : A →+* B) (hf : ∀ u : KilledUnit A, ¬IsUnit (1 - f u.val))

/-- Push the two families of coefficients forward, adding multiplicities when indices
coincide. Only preservation of killed units is required in addition to the ring map. -/
def map : FiveTermCertificate A →+ FiveTermCertificate B :=
  (Finsupp.mapDomain.addMonoidHom fun p : Pair A =>
    (⟨(f p.val.1, f p.val.2), p.property.map f⟩ : Pair B)).prodMap
    (Finsupp.mapDomain.addMonoidHom fun u : KilledUnit A =>
      (⟨Units.map (f : A →* B) u.val, hf u⟩ : KilledUnit B))

theorem map_apply (c : FiveTermCertificate A) :
    map f hf c =
      (c.1.mapDomain fun p => ⟨(f p.val.1, f p.val.2), p.property.map f⟩,
        c.2.mapDomain fun u => ⟨Units.map (f : A →* B) u.val, hf u⟩) :=
  (rfl)

@[simp]
theorem map_id (h : ∀ u : KilledUnit A, ¬IsUnit (1 - RingHom.id A u.val)) :
    map (RingHom.id A) h = AddMonoidHom.id (FiveTermCertificate A) := by
  apply AddMonoidHom.ext
  intro c
  simp [map_apply]

theorem map_comp (g : B →+* C) (hg : ∀ u : KilledUnit B, ¬IsUnit (1 - g u.val)) :
    map (g.comp f) (fun u => by
      simpa using hg ⟨Units.map (f : A →* B) u.val, by simpa using hf u⟩) =
      (map g hg).comp (map f hf) := by
  apply AddMonoidHom.ext
  intro c
  -- Express the composite as a monoid homomorphism so that Units.map_comp applies.
  have hcomp : (g.comp f : A →* C) = (g : B →* C).comp (f : A →* B) := by
    simpa only [RingHom.toMonoidHom_eq_coe] using RingHom.toMonoidHom_comp g f
  simp only [map_apply, AddMonoidHom.comp_apply, ← Finsupp.mapDomain_comp,
    Function.comp_def, RingHom.comp_apply, hcomp, Units.map_comp, MonoidHom.comp_apply]

end Ring

/-! ### Evaluation and validity -/

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Evaluate the relations with their specified multiplicities in the free group on units. -/
def eval : FiveTermCertificate A →+ FreeAddCommGroup Aˣ :=
  ((Finsupp.linearCombination ℤ fun p : Pair A => preBlochFiveTerm p.val.1 p.val.2).coprod
    (Finsupp.linearCombination ℤ fun u : KilledUnit A => of u.val)).toAddMonoidHom

theorem eval_apply (c : FiveTermCertificate A) :
    eval c = c.1.sum (fun p n => n • preBlochFiveTerm p.val.1 p.val.2) +
      c.2.sum (fun u n => n • of u.val) := by
  simp only [eval, LinearMap.toAddMonoidHom_coe, LinearMap.coprod_apply,
    Finsupp.linearCombination_apply]

@[simp]
theorem eval_single_pair (p : Pair A) (n : ℤ) :
    eval (Finsupp.single p n, 0) = n • preBlochFiveTerm p.val.1 p.val.2 := by
  simp [eval]

@[simp]
theorem eval_single_killedUnit (u : KilledUnit A) (n : ℤ) :
    eval (0, Finsupp.single u n) = n • of u.val := by
  simp [eval]

/-- A certificate is valid for an expression when its evaluation equals that expression
in the free abelian group. -/
def Valid (c : FiveTermCertificate A) (z : FreeAddCommGroup Aˣ) : Prop := eval c = z

variable {c d : FiveTermCertificate A} {z w : FreeAddCommGroup Aˣ}

theorem valid_iff : c.Valid z ↔ eval c = z := Iff.rfl

/-- Only the coefficients occurring on at least one side need to be compared. -/
theorem valid_iff_coeff [DecidableEq Aˣ] :
    c.Valid z ↔ ∀ u ∈ (eval c).support ∪ z.support, coeff u (eval c) = coeff u z := by
  rw [valid_iff, ← (equivFinsupp Aˣ).injective.eq_iff, ← DFunLike.coe_fn_eq,
    Function.ext_iff_support_union, Finsupp.fun_support_eq, Finsupp.fun_support_eq,
    ← Finset.coe_union]
  simp only [Finset.mem_coe, equivFinsupp_apply, support, coeff, AddMonoidHom.comp_apply,
    FunLike.evalAddMonoidHom_apply]

theorem Valid.add (hc : c.Valid z) (hd : d.Valid w) : (c + d).Valid (z + w) := by
  rw [valid_iff, map_add, valid_iff.mp hc, valid_iff.mp hd]

theorem Valid.neg (hc : c.Valid z) : (-c).Valid (-z) := by
  rw [valid_iff, map_neg, valid_iff.mp hc]

theorem Valid.sub (hc : c.Valid z) (hd : d.Valid w) : (c - d).Valid (z - w) := by
  rw [valid_iff, map_sub, valid_iff.mp hc, valid_iff.mp hd]

theorem Valid.zsmul (hc : c.Valid z) (n : ℤ) : (n • c).Valid (n • z) := by
  rw [valid_iff, map_zsmul, valid_iff.mp hc]

/-- For an admissible pair `(x, y)`, subtracting the reflected five-term relation certifies
`[x] + [1 - x] = [y] + [1 - y]` in the pre-Bloch group. Over a field, both sums represent
the universal class. -/
theorem valid_reflection {x y : A} (h : IsFiveTermAdmissible x y) :
    Valid (A := A) (Finsupp.single ⟨(x, y), h⟩ 1 - Finsupp.single ⟨(1 - y, 1 - x), h.one_sub⟩ 1,
      0) (preBlochRawSymbol x + preBlochRawSymbol (1 - x) -
        (preBlochRawSymbol y + preBlochRawSymbol (1 - y))) := by
  have single {a b : A} (hab : IsFiveTermAdmissible a b) :
      Valid (A := A) (Finsupp.single ⟨(a, b), hab⟩ 1, 0) (preBlochFiveTerm a b) := by
    simp [valid_iff]
  simpa [preBlochFiveTerm_sub_preBlochFiveTerm_one_sub h] using (single h).sub (single h.one_sub)

/-- Evaluation has image exactly the defining subgroup of the pre-Bloch group. -/
@[simp]
theorem range_eval : (eval (A := A)).range = preBlochRelations A := by
  apply le_antisymm
  · simp only [eval, ← LinearMap.range_toAddSubgroup, LinearMap.range_coprod,
      Finsupp.range_linearCombination, ← Submodule.span_union,
      Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.closure_le]
    rintro _ (⟨p, rfl⟩ | ⟨u, rfl⟩)
    · exact preBlochFiveTerm_mem_preBlochRelations p.property
    · dsimp only
      rw [← preBlochRawSymbol_coe]
      exact preBlochRawSymbol_mem_preBlochRelations
        fun h => u.property (mem_exceptionalUnits.mp h).2
  · refine preBlochRelations_le_iff.mpr ⟨fun u hu => ?_, fun x y h => ?_⟩
    · by_cases h : IsUnit u
      · obtain ⟨v, rfl⟩ := h
        have hv : ¬IsUnit (1 - (v : A)) :=
          fun h => hu (mem_exceptionalUnits.mpr ⟨v.isUnit, h⟩)
        exact ⟨(0, Finsupp.single ⟨v, hv⟩ 1), by simp⟩
      · rw [preBlochRawSymbol_of_not_isUnit h]
        exact zero_mem _
    · exact ⟨(Finsupp.single ⟨(x, y), h⟩ 1, 0), by simp⟩

/-- A finite certificate exists for each relation, and only for relations. -/
theorem mem_preBlochRelations_iff :
    z ∈ preBlochRelations A ↔ ∃ c : FiveTermCertificate A, c.Valid z := by
  rw [← range_eval, AddMonoidHom.mem_range]
  simp only [valid_iff]

/-- Equality in the pre-Bloch group is witnessed by a certificate for the difference. -/
theorem mk_eq_mk_iff :
    preBloch.mk A z = preBloch.mk A w ↔ ∃ c : FiveTermCertificate A, c.Valid (z - w) := by
  rw [← sub_eq_zero, ← map_sub, preBloch.mk_eq_zero_iff, mem_preBlochRelations_iff]

/-- A certificate proves vanishing of the class of its evaluation. -/
theorem Valid.mk_eq_zero (hc : c.Valid z) : preBloch.mk A z = 0 :=
  preBloch.mk_eq_zero_iff.mpr (mem_preBlochRelations_iff.mpr ⟨c, hc⟩)

/-- A certified relation vanishes modulo every natural number, including zero. -/
theorem Valid.modN_mkQ_eq_zero (hc : c.Valid z) (n : ℕ) :
    ModN.mkQ n (preBloch.mk A z) = 0 := by
  rw [hc.mk_eq_zero, map_zero]

/-! ### The coefficient of one over a field -/

section Field

variable {F : Type*} [Field F]

/-- In a field the only killed unit is one, so the second component contributes just
its coefficient at one times the free generator `[1]`. -/
theorem eval_field (c : FiveTermCertificate F) :
    eval c = c.1.sum (fun p n => n • preBlochFiveTerm p.val.1 p.val.2) +
      c.2 ⟨1, by simp⟩ • of (1 : Fˣ) := by
  let one : KilledUnit F := ⟨1, by simp⟩
  have h : c.2.support ⊆ {one} := by
    intro u _
    apply Finset.mem_singleton.mpr
    apply Subtype.ext
    apply Units.ext
    symm
    simpa only [one, Units.val_one, isUnit_iff_ne_zero, not_not, sub_eq_zero] using u.property
  rw [eval_apply, Finsupp.support_subset_singleton.mp h]
  simp [one]

/-- Over a field a relation admits finitely supported pair multiplicities and a single
integer coefficient for `[1]`. This form leaves no quantification over killed units. -/
theorem mem_preBlochRelations_iff_field {z : FreeAddCommGroup Fˣ} :
    z ∈ preBlochRelations F ↔ ∃ (a : Pair F →₀ ℤ) (k : ℤ),
      a.sum (fun p n => n • preBlochFiveTerm p.val.1 p.val.2) + k • of (1 : Fˣ) = z := by
  rw [mem_preBlochRelations_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.1, c.2 ⟨1, by simp⟩, (eval_field c).symm.trans (valid_iff.mp hc)⟩
  · rintro ⟨a, k, rfl⟩
    exact ⟨(a, Finsupp.single ⟨1, by simp⟩ k), by simp [valid_iff, eval_field]⟩

end Field

/-! ### Transport of certificates -/

variable (f : A →+* B) (hf : ∀ u : KilledUnit A, ¬IsUnit (1 - f u.val))

/-- Evaluation commutes with pushforward, even when the ring map identifies units. -/
@[simp]
theorem eval_map (c : FiveTermCertificate A) :
    eval (map f hf c) = FreeAddCommGroup.map (Units.map (f : A →* B)) (eval c) := by
  rw [map_apply, ← AddMonoidHom.coe_toIntLinearMap (FreeAddCommGroup.map (Units.map (f : A →* B)))]
  simp only [eval, LinearMap.toAddMonoidHom_coe, LinearMap.coprod_apply,
    Finsupp.linearCombination_mapDomain, map_add, Finsupp.apply_linearCombination]
  have hp (p : Pair A) := map_preBlochFiveTerm f p.property
  simp only [Function.comp_def, AddMonoidHom.coe_toIntLinearMap, map_of_apply, hp]

/-- A valid certificate maps to a certificate for the image of the free expression. -/
theorem Valid.map (hc : c.Valid z) :
    Valid (FiveTermCertificate.map f hf c) (FreeAddCommGroup.map (Units.map (f : A →* B)) z) := by
  rw [valid_iff, eval_map, valid_iff.mp hc]

end FiveTermCertificate

end TauCeti
