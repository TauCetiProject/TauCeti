/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RepresentationTheory.Species.PiBimodule
public import TauCeti.RingTheory.Idempotents.Corner.RadicalLayer
public import TauCeti.RingTheory.Finiteness.Basic

/-!
# The species of a basic artinian ring

Given a presentation of the radical quotient of `B` as a product of division rings,
`TauCeti.Species.ofRadicalQuotient` applies `Species.ofPiBimodule` to the first radical
layer `J/J²`. Only the individual components need to be finite on each side. For a ring
artinian on both sides these instances follow from Hopkins–Levitzki and finite generation
of the radical on each side.

For left modules the arrow from `i` to `j` is the corner cut out on the left by the
target idempotent and on the right by the source idempotent. No coefficient ring
or system of orthogonal lifts in `B` is required.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, §4, p. 238, with the left module convention.
-/

public noncomputable section

open MulOpposite Ideal.CotangentBimodule

universe u v

namespace TauCeti.Species

variable {B : Type u} [Ring B]

local notation "J" => Ring.jacobson B
local notation "N" => Ideal.CotangentBimodule (Ring.jacobson B)

section

variable {S : Type*} [Semiring S]

/-- The first radical layer of `B`, viewed as an `S`-bimodule through the presentation
`e` of the radical quotient. Indexing the type by `e` lets typeclass search recover
the two actions from the layer. -/
def RadicalLayer (_e : B ⧸ J ≃+* S) : Type u := N

namespace RadicalLayer

variable (e : B ⧸ Ring.jacobson B ≃+* S)

-- Keep the transported actions tied to the chosen presentation.
@[no_expose]
instance : AddCommGroup (RadicalLayer e) := inferInstanceAs (AddCommGroup N)

@[no_expose]
instance : Module S (RadicalLayer e) := Module.compHom N e.symm.toRingHom

@[no_expose]
instance : Module Sᵐᵒᵖ (RadicalLayer e) := Module.compHom N (RingEquiv.op e.symm).toRingHom

instance : SMulCommClass S Sᵐᵒᵖ (RadicalLayer e) :=
  ⟨fun a b x ↦ smul_comm (α := N) (e.symm a) (op (e.symm b.unop)) x⟩

instance [Module.Finite (B ⧸ J) N] : Module.Finite S (RadicalLayer e) :=
  Module.Finite.compHom_of_surjective (M := N) e.symm.toRingHom e.symm.surjective

instance [Module.Finite (B ⧸ J)ᵐᵒᵖ N] : Module.Finite Sᵐᵒᵖ (RadicalLayer e) :=
  Module.Finite.compHom_of_surjective (M := N) (RingEquiv.op e.symm).toRingHom
    (RingEquiv.op e.symm).surjective

/-- Forget the presentation of the two scalar actions on the radical layer. -/
def equiv : RadicalLayer e ≃+ N := AddEquiv.refl N

@[simp]
theorem equiv_smul (s : S) (x : RadicalLayer e) :
    equiv e (s • x) = e.symm s • equiv e x :=
  (rfl)

@[simp]
theorem equiv_op_smul (s : S) (x : RadicalLayer e) :
    equiv e (op s • x) = op (e.symm s) • equiv e x :=
  (rfl)

end RadicalLayer

end

section

variable {ι : Type v} {D : ι → Type u} [∀ i, DivisionRing (D i)]
  (e : B ⧸ Ring.jacobson B ≃+* ∀ i, D i)
  [∀ i j, Module.Finite (D j) (PiBimodule.vertexComponent D ℕ (RadicalLayer e) j i)]
  [∀ i j, Module.Finite (D i)ᵐᵒᵖ (PiBimodule.vertexComponent D ℕ (RadicalLayer e) j i)]

/-- The species of a ring with a given decomposition of its radical quotient. -/
abbrev ofRadicalQuotient : Species.{u} ι := ofPiBimodule D (RadicalLayer e)

end

namespace ofRadicalQuotient

variable {ι : Type v} {D : ι → Type*} [∀ i, Semiring (D i)]
  (e : B ⧸ Ring.jacobson B ≃+* ∀ i, D i) (i j : ι)

-- This is definitionally `(ofRadicalQuotient e).M i j` when the species is defined.
-- The description of the arrows does not need finiteness or division.
local notation "V" => (PiBimodule.vertexComponent D ℕ (RadicalLayer e) j i)
local notation "q" => Ideal.Quotient.mk J

/-- View an arrow as a class modulo the square of the radical. -/
def toQuotientSquare : V →+ B ⧸ J ^ 2 :=
  (Ideal.CotangentBimodule.toQuotientSquare J).toAddMonoidHom.comp
    ((RadicalLayer.equiv e).toAddMonoidHom.comp
      (PiBimodule.vertexComponent D ℕ (RadicalLayer e) j i).subtype.toAddMonoidHom)

theorem toQuotientSquare_apply (x : V) :
    toQuotientSquare e i j x =
      Ideal.CotangentBimodule.toQuotientSquare J (RadicalLayer.equiv e x.val) :=
  (rfl)

theorem toQuotientSquare_injective : Function.Injective (toQuotientSquare e i j) :=
  (Ideal.CotangentBimodule.toQuotientSquare_injective J).comp
    ((RadicalLayer.equiv e).injective.comp Subtype.val_injective)

/-- Left multiplication by any element of `B` acts through its target coordinate. -/
@[simp]
theorem toQuotientSquare_smul (f : B) (x : V) :
    toQuotientSquare e i j (e (q f) j • x) =
      Ideal.Quotient.mk (J ^ 2) f * toQuotientSquare e i j x := by
  rw [← PiBimodule.smul_vertexComponent D _ j i (e (q f))]
  simp only [toQuotientSquare_apply, PiBimodule.coe_pi_smul_vertexComponent,
    RadicalLayer.equiv_smul, RingEquiv.symm_apply_apply, toQuotientSquare_mk_smul]

/-- Right multiplication by any element of `B` acts through its source coordinate. -/
@[simp]
theorem toQuotientSquare_op_smul (g : B) (x : V) :
    toQuotientSquare e i j (op (e (q g) i) • x) =
      toQuotientSquare e i j x * Ideal.Quotient.mk (J ^ 2) g := by
  rw [← unop_op (e (q g)), ← PiBimodule.op_smul_vertexComponent]
  simp only [toQuotientSquare_apply, PiBimodule.coe_op_pi_smul_vertexComponent,
    RadicalLayer.equiv_op_smul, RingEquiv.symm_apply_apply, toQuotientSquare_op_mk_smul]

variable [DecidableEq ι] {i j} {f g : B}

local notation "ε" => (fun i : ι ↦ Pi.single (M := D) i 1)

/-- The vertex projection on the radical layer computes the two-sided corner. -/
theorem toQuotientSquare_projectVertex (hf : e (q f) = ε j) (hg : e (q g) = ε i)
    (x : RadicalLayer e) :
    toQuotientSquare e i j (PiBimodule.projectVertex D ℕ (RadicalLayer e) j i x) =
      Ideal.CotangentBimodule.toQuotientSquare J (q f • op (q g) • RadicalLayer.equiv e x) := by
  rw [toQuotientSquare_apply, PiBimodule.coe_projectVertex, RadicalLayer.equiv_smul,
    RadicalLayer.equiv_op_smul, e.symm_apply_eq.mpr hf.symm, e.symm_apply_eq.mpr hg.symm]

variable (k : Type*) [CommSemiring k] [Algebra k B]

/-- Every element of the corner is the image of an arrow, regardless of the choice of
representatives of the two vertex idempotents. -/
theorem mem_radicalLayerCorner_iff (hf : e (q f) = ε j) (hg : e (q g) = ε i)
    {z : B ⧸ J ^ 2} :
    z ∈ radicalLayerCorner k J f g ↔ ∃ x : V, toQuotientSquare e i j x = z := by
  rw [mem_radicalLayerCorner_iff_exists_smul, (RadicalLayer.equiv e).surjective.exists]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, toQuotientSquare_projectVertex e hf hg x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, by rw [← toQuotientSquare_projectVertex e hf hg, PiBimodule.projectVertex_coe]⟩

/-- Identify the additive group of an arrow with the corresponding corner of the
first radical layer in `B/J²`. The two scalar actions are computed by
`toQuotientSquare_smul` and `toQuotientSquare_op_smul`. -/
def radicalLayerCornerEquiv (hf : e (q f) = ε j) (hg : e (q g) = ε i) :
    V ≃+ radicalLayerCorner k J f g :=
  AddEquiv.ofBijective ((toQuotientSquare e i j).codRestrict _ fun x ↦
    (mem_radicalLayerCorner_iff e k hf hg).mpr ⟨x, rfl⟩) (by
      constructor
      · exact fun _ _ h ↦ toQuotientSquare_injective e i j (congrArg Subtype.val h)
      · intro z
        obtain ⟨x, hx⟩ := (mem_radicalLayerCorner_iff e k hf hg).mp z.property
        exact ⟨x, Subtype.ext hx⟩)

@[simp]
theorem coe_radicalLayerCornerEquiv (hf : e (q f) = ε j) (hg : e (q g) = ε i) (x : V) :
    (radicalLayerCornerEquiv e k hf hg x : B ⧸ J ^ 2) = toQuotientSquare e i j x :=
  (rfl)

@[simp]
theorem toQuotientSquare_radicalLayerCornerEquiv_symm (hf : e (q f) = ε j)
    (hg : e (q g) = ε i) (z : radicalLayerCorner k J f g) :
    toQuotientSquare e i j ((radicalLayerCornerEquiv e k hf hg).symm z) = z := by
  rw [← coe_radicalLayerCornerEquiv e k hf hg, AddEquiv.apply_symm_apply]

end ofRadicalQuotient

end TauCeti.Species
