/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Bimodule
public import TauCeti.RingTheory.Idempotents.Corner.RadicalLayer
import TauCeti.RingTheory.Finiteness.Basic

/-!
# The conormal bimodule over a presented quotient

A presentation `e : B ⧸ I ≃+* S` makes `I/I²` into an `S`-bimodule. The additive
equivalence `e.cotangentBimoduleEquiv` identifies this with `I.CotangentBimodule`
and transports both scalar actions in both directions.

For a product of semirings, the component at target `j` and source `i` maps into
`B/I²`. Given lifts `f` and `g` of the coordinate idempotents at `j` and `i`,
`e.radicalLayerCornerEquiv` identifies the component with the corner `f (I/I²) g`.
Only the classes of the lifts modulo `I` matter. The lifts need not be idempotents.
-/

public noncomputable section

open TauCeti MulOpposite

universe u

namespace RingEquiv

variable {B : Type u} [Ring B] {I : Ideal B} [I.IsTwoSided]

section Transport

variable {S : Type*} [Semiring S]

/-- The conormal bimodule of `I` with both actions transported to `S`. Indexing the type
by the presentation lets typeclass search recover the chosen actions. -/
def CotangentBimodule (_e : B ⧸ I ≃+* S) : Type u := I.CotangentBimodule

variable (e : B ⧸ I ≃+* S)

@[no_expose]
instance : AddCommGroup e.CotangentBimodule :=
  inferInstanceAs (AddCommGroup I.CotangentBimodule)

@[no_expose]
instance : Module S e.CotangentBimodule :=
  Module.compHom I.CotangentBimodule e.symm.toRingHom

@[no_expose]
instance : Module Sᵐᵒᵖ e.CotangentBimodule :=
  Module.compHom I.CotangentBimodule (RingEquiv.op e.symm).toRingHom

instance : SMulCommClass S Sᵐᵒᵖ e.CotangentBimodule :=
  ⟨fun a b x ↦ smul_comm (α := I.CotangentBimodule) (e.symm a) (MulOpposite.op (e.symm b.unop)) x⟩

instance [Module.Finite (B ⧸ I) I.CotangentBimodule] : Module.Finite S e.CotangentBimodule :=
  Module.Finite.compHom_of_surjective (M := I.CotangentBimodule) e.symm.toRingHom e.symm.surjective

instance [Module.Finite (B ⧸ I)ᵐᵒᵖ I.CotangentBimodule] : Module.Finite Sᵐᵒᵖ e.CotangentBimodule :=
  Module.Finite.compHom_of_surjective (M := I.CotangentBimodule) (RingEquiv.op e.symm).toRingHom
    (RingEquiv.op e.symm).surjective

/-- Forget the presentation of the two scalar actions on `I/I²`. -/
def cotangentBimoduleEquiv : e.CotangentBimodule ≃+ I.CotangentBimodule :=
  AddEquiv.refl I.CotangentBimodule

@[simp]
theorem cotangentBimoduleEquiv_smul (s : S) (x : e.CotangentBimodule) :
    e.cotangentBimoduleEquiv (s • x) = e.symm s • e.cotangentBimoduleEquiv x :=
  (rfl)

@[simp]
theorem cotangentBimoduleEquiv_op_smul (s : S) (x : e.CotangentBimodule) :
    e.cotangentBimoduleEquiv (MulOpposite.op s • x) =
      MulOpposite.op (e.symm s) • e.cotangentBimoduleEquiv x :=
  (rfl)

-- Transport the scalars before quotient actions on representatives simplify.
@[simp↓]
theorem cotangentBimoduleEquiv_symm_smul (a : B ⧸ I) (x : I.CotangentBimodule) :
    e.cotangentBimoduleEquiv.symm (a • x) = e a • e.cotangentBimoduleEquiv.symm x := by
  apply e.cotangentBimoduleEquiv.injective
  simp

@[simp↓]
theorem cotangentBimoduleEquiv_symm_op_smul (a : B ⧸ I) (x : I.CotangentBimodule) :
    e.cotangentBimoduleEquiv.symm (MulOpposite.op a • x) =
      MulOpposite.op (e a) • e.cotangentBimoduleEquiv.symm x := by
  apply e.cotangentBimoduleEquiv.injective
  simp

end Transport

section Product

variable {ι : Type*} {D : ι → Type*} [∀ i, Semiring (D i)]
  (e : B ⧸ I ≃+* ∀ i, D i) (i j : ι)

local notation "V" => (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i)
local notation "q" => Ideal.Quotient.mk I

/-- Include the component with source `i` and target `j` in `B/I²`. -/
def vertexComponentToQuotientSquare : V →+ B ⧸ I ^ 2 :=
  I.cotangentBimoduleToQuotientSquare.toAddMonoidHom.comp
    (e.cotangentBimoduleEquiv.toAddMonoidHom.comp
      (PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i).subtype.toAddMonoidHom)

theorem vertexComponentToQuotientSquare_apply (x : V) :
    e.vertexComponentToQuotientSquare i j x =
      I.cotangentBimoduleToQuotientSquare (e.cotangentBimoduleEquiv x.val) :=
  (rfl)

theorem vertexComponentToQuotientSquare_injective :
    Function.Injective (e.vertexComponentToQuotientSquare i j) :=
  I.cotangentBimoduleToQuotientSquare_injective.comp
    (e.cotangentBimoduleEquiv.injective.comp Subtype.val_injective)

/-- Left multiplication by any element of `B` acts through its target coordinate. -/
@[simp]
theorem vertexComponentToQuotientSquare_smul (f : B) (x : V) :
    e.vertexComponentToQuotientSquare i j (e (q f) j • x) =
      Ideal.Quotient.mk (I ^ 2) f * e.vertexComponentToQuotientSquare i j x := by
  rw [← PiBimodule.smul_vertexComponent D _ j i (e (q f))]
  simp only [vertexComponentToQuotientSquare_apply, PiBimodule.coe_pi_smul_vertexComponent,
    cotangentBimoduleEquiv_smul, symm_apply_apply, I.cotangentBimoduleToQuotientSquare_mk_smul]

/-- Right multiplication by any element of `B` acts through its source coordinate. -/
@[simp]
theorem vertexComponentToQuotientSquare_op_smul (g : B) (x : V) :
    e.vertexComponentToQuotientSquare i j (MulOpposite.op (e (q g) i) • x) =
      e.vertexComponentToQuotientSquare i j x * Ideal.Quotient.mk (I ^ 2) g := by
  rw [← unop_op (e (q g)), ← PiBimodule.op_smul_vertexComponent]
  simp only [vertexComponentToQuotientSquare_apply, PiBimodule.coe_op_pi_smul_vertexComponent,
    cotangentBimoduleEquiv_op_smul, symm_apply_apply,
    I.cotangentBimoduleToQuotientSquare_op_mk_smul]

variable [DecidableEq ι] {i j} {f g : B}

local notation "ε" => (fun i : ι ↦ Pi.single (M := D) i 1)

/-- The vertex projection on `I/I²` computes the two-sided corner. -/
theorem vertexComponentToQuotientSquare_projectVertex (hf : e (q f) = ε j)
    (hg : e (q g) = ε i) (x : e.CotangentBimodule) :
    e.vertexComponentToQuotientSquare i j (PiBimodule.projectVertex D ℕ e.CotangentBimodule j i x) =
      I.cotangentBimoduleToQuotientSquare
        (q f • MulOpposite.op (q g) • e.cotangentBimoduleEquiv x) := by
  simp only [vertexComponentToQuotientSquare_apply, PiBimodule.coe_projectVertex,
    cotangentBimoduleEquiv_smul, cotangentBimoduleEquiv_op_smul, e.symm_apply_eq.mpr hf.symm,
    e.symm_apply_eq.mpr hg.symm]

variable (k : Type*) [CommSemiring k] [Algebra k B]

/-- The image of the component is the corner cut out by any two lifts of the
coordinate idempotents. -/
theorem mem_radicalLayerCorner_iff (hf : e (q f) = ε j) (hg : e (q g) = ε i)
    {z : B ⧸ I ^ 2} :
    z ∈ radicalLayerCorner k I f g ↔ ∃ x : V, e.vertexComponentToQuotientSquare i j x = z := by
  rw [mem_radicalLayerCorner_iff_exists_smul, e.cotangentBimoduleEquiv.surjective.exists]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, e.vertexComponentToQuotientSquare_projectVertex hf hg x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, by
      rw [← e.vertexComponentToQuotientSquare_projectVertex hf hg, PiBimodule.projectVertex_coe]⟩

/-- Identify the component at target `j` and source `i` with the corner of `I/I²` in
`B/I²`. The two scalar actions are computed by `vertexComponentToQuotientSquare_smul`
and `vertexComponentToQuotientSquare_op_smul`. -/
def radicalLayerCornerEquiv (hf : e (q f) = ε j) (hg : e (q g) = ε i) :
    V ≃+ radicalLayerCorner k I f g :=
  AddEquiv.ofBijective ((e.vertexComponentToQuotientSquare i j).codRestrict _ fun x ↦
    (e.mem_radicalLayerCorner_iff k hf hg).mpr ⟨x, rfl⟩) (by
      constructor
      · exact fun _ _ h ↦ e.vertexComponentToQuotientSquare_injective i j (congrArg Subtype.val h)
      · intro z
        obtain ⟨x, hx⟩ := (e.mem_radicalLayerCorner_iff k hf hg).mp z.property
        exact ⟨x, Subtype.ext hx⟩)

@[simp]
theorem coe_radicalLayerCornerEquiv (hf : e (q f) = ε j) (hg : e (q g) = ε i) (x : V) :
    (e.radicalLayerCornerEquiv k hf hg x : B ⧸ I ^ 2) = e.vertexComponentToQuotientSquare i j x :=
  (rfl)

@[simp]
theorem vertexComponentToQuotientSquare_radicalLayerCornerEquiv_symm (hf : e (q f) = ε j)
    (hg : e (q g) = ε i) (z : radicalLayerCorner k I f g) :
    e.vertexComponentToQuotientSquare i j ((e.radicalLayerCornerEquiv k hf hg).symm z) = z := by
  rw [← e.coe_radicalLayerCornerEquiv k hf hg, AddEquiv.apply_symm_apply]

end Product

/-- Two presentations of the same quotient that agree up to coordinate isomorphisms
give semilinearly equivalent components of the conormal bimodule. The equivalence fixes
their common image in `B/I²`, which determines it uniquely. -/
theorem exists_vertexComponentEquiv {ι κ : Type*} {D : ι → Type*} {E : κ → Type*}
    [∀ i, Semiring (D i)] [∀ k, Semiring (E k)]
    (e : B ⧸ I ≃+* ∀ i, D i) (f : B ⧸ I ≃+* ∀ k, E k)
    {σ : ι ≃ κ} {d : ∀ i, D i ≃+* E (σ i)}
    (h : ∀ i x, f x (σ i) = d i (e x i)) (i j : ι) :
    ∃ t : PiBimodule.vertexComponent D ℕ e.CotangentBimodule j i ≃+
        PiBimodule.vertexComponent E ℕ f.CotangentBimodule (σ j) (σ i),
      (∀ x, f.vertexComponentToQuotientSquare (σ i) (σ j) (t x) =
        e.vertexComponentToQuotientSquare i j x) ∧
      (∀ (a : D j) x, t (a • x) = d j a • t x) ∧
      ∀ (b : D i) x, t (MulOpposite.op b • x) = MulOpposite.op (d i b) • t x := by
  classical
  have lift (k : ι) : ∃ b : B, e (Ideal.Quotient.mk I b) = Pi.single k (1 : D k) ∧
      f (Ideal.Quotient.mk I b) = Pi.single (σ k) (1 : E (σ k)) := by
    obtain ⟨b, hb⟩ := (e.surjective.comp (Ideal.Quotient.mk_surjective (I := I)))
      (Pi.single k (1 : D k))
    rw [Function.comp_apply] at hb
    refine ⟨b, hb, ?_⟩
    funext l
    obtain ⟨l, rfl⟩ := σ.surjective l
    rw [h, hb]
    by_cases hl : l = k
    · subst l
      simp
    · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (σ.injective.ne hl)]
  obtain ⟨g, hi, hi'⟩ := lift i
  obtain ⟨p, hj, hj'⟩ := lift j
  let t := (e.radicalLayerCornerEquiv ℕ hj hi).trans (f.radicalLayerCornerEquiv ℕ hj' hi').symm
  have ht : ∀ x, f.vertexComponentToQuotientSquare (σ i) (σ j) (t x) =
      e.vertexComponentToQuotientSquare i j x := by
    intro x
    simp [t]
  have surj (k : ι) : Function.Surjective fun b ↦ e (Ideal.Quotient.mk I b) k :=
    (Function.surjective_eval k).comp (e.surjective.comp Ideal.Quotient.mk_surjective)
  refine ⟨t, ht, ?_, ?_⟩
  · intro a x
    obtain ⟨b, rfl⟩ := surj j a
    apply f.vertexComponentToQuotientSquare_injective
    rw [← h]
    simp only [ht, vertexComponentToQuotientSquare_smul]
  · intro a x
    obtain ⟨b, rfl⟩ := surj i a
    apply f.vertexComponentToQuotientSquare_injective
    rw [← h]
    simp only [ht, vertexComponentToQuotientSquare_op_smul]

end RingEquiv
