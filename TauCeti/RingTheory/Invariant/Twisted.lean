/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Invariant.ModuleDescent
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.Module.Projective.RestrictScalars
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Invariant.Free

/-!
# Twisted invariants of a group acting on a commutative ring

Let a monoid `G` act on a commutative ring `R` by ring automorphisms and let `c : G → Rˣ`. The
`c`-twisted invariants `TauCeti.twistedInvariants c` are the elements `f` with
`g • f = (c g)⁻¹ * f` for every `g`, equivalently `c g * g • f = f`. They form a module over the
fixed subring `Rᴳ`; for `c = 1` they are `Rᴳ` itself. When `c` is a cocycle,
`c (g * h) = c g * g • c h`, the rule `f ↦ c g * g • f` is a semilinear action of `G` on the free
module `R`, and the twisted invariants are its invariants. These are the sections over one
affinoid of the twisted character sheaves attached to a continuous cocycle on a pro-étale Galois
tower.

The file proves the two algebraic comparisons behind the local structure of these sheaves.

* *Change of level.* Let `B` be the fixed ring of the kernel of a surjection `q : G →* H`,
  embedded in `C` by `i`, with the quotient action of `H`. If `c g * u = g • u * i (c₀ (q g))`
  for a unit `u` of `C` and a function `c₀ : H → Bˣ`, then `z ↦ z * u` identifies the
  `c`-twisted invariants of `C` with the `c₀`-twisted invariants of `B`
  (`TauCeti.twistedInvariantsInflationEquiv`). No cocycle condition is needed for this.
* *Finite-level lines.* For a free action of a finite group `G` on `B`, that is when `B` is a
  finite étale `G`-torsor over `Bᴳ` (`TauCeti.Algebra.isFiniteEtaleTorsor_iff`), and a cocycle `c`,
  the twisted invariants descend the free line: `B ⊗[Bᴳ] (twistedInvariants c) ≃ B`
  (`TauCeti.baseChangeTwistedInvariantsEquiv`). Hence they form a finite projective
  `Bᴳ`-module of rank one at every prime. No hypothesis on the order of `G` is made, so the
  averaging projector `|G|⁻¹ ∑ g, c g * g • ·` need not exist.

## Main definitions

* `TauCeti.twistedInvariants`: the `Rᴳ`-submodule of `c`-twisted invariants of `R`.
* `TauCeti.twistedInvariantsInflationEquiv`: the change-of-level comparison, multiplication
  by `u`.
* `TauCeti.baseChangeTwistedInvariantsEquiv`: the descent isomorphism
  `B ⊗[Bᴳ] (twistedInvariants c) ≃ₗ[B] B`, `b ⊗ f ↦ b * f`.

## Main results

* `TauCeti.twistedInvariants_one`: the untwisted invariants are the fixed subring.
* `TauCeti.twistedInvariants_eq_span_singleton`: a unit eigenvector spans the twisted invariants.
* `TauCeti.finite_twistedInvariants`, `TauCeti.projective_twistedInvariants`,
  `TauCeti.rankAtStalk_twistedInvariants`: for a free action of a finite group, the twisted
  invariants of a cocycle are finite projective of constant rank one.

## References

* P. Chojecki, D. Hansen and C. Johansson, *Overconvergent modular forms and perfectoid Shimura
  curves*, Doc. Math. **22** (2017), Definition 2.18, the paragraph after Proposition 2.27 and
  Theorem 2.28.
* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. **52** (1965), 15–33, §1.
-/

public section

open TensorProduct

namespace TauCeti

section Defs

variable {G R : Type*} [Monoid G] [CommRing R] [MulSemiringAction G R]

/-- The `c`-twisted invariants `{f | ∀ g, g • f = (c g)⁻¹ * f}` of a ring with an action by ring
automorphisms, as a module over the fixed subring. The function `c` need not be a cocycle for
this to be closed under addition and invariant scalars. -/
def twistedInvariants (c : G → Rˣ) : Submodule (FixedPoints.subring R G) R where
  carrier := {f | ∀ g : G, g • f = ((c g)⁻¹ : Rˣ) * f}
  zero_mem' := by simp
  add_mem' {f f'} hf hf' g := by
    simp only [Set.mem_ofPred_eq] at hf hf' ⊢
    rw [smul_add, hf g, hf' g, mul_add]
  smul_mem' a f hf g := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [Subring.smul_def, smul_eq_mul, smul_mul', a.property g, hf g, mul_left_comm]

variable {c : G → Rˣ} {f : R}

/-- Membership in the twisted invariants, as in the definition. -/
@[simp]
theorem mem_twistedInvariants : f ∈ twistedInvariants c ↔ ∀ g : G, g • f = ((c g)⁻¹ : Rˣ) * f :=
  Iff.rfl

/-- The twisted invariants are the fixed points of `f ↦ c g * g • f`. -/
theorem mem_twistedInvariants_iff_mul_smul_eq :
    f ∈ twistedInvariants c ↔ ∀ g : G, (c g : R) * g • f = f := by
  refine forall_congr' fun g ↦ ?_
  rw [← Units.mul_right_inj (c g), ← mul_assoc, Units.mul_inv, one_mul, eq_comm]

/-- For the trivial twist, the twisted invariants are the fixed subring. -/
@[simp]
theorem twistedInvariants_one : twistedInvariants (1 : G → Rˣ) = 1 := by
  ext f
  simp only [mem_twistedInvariants, Pi.one_apply, inv_one, Units.val_one, one_mul,
    Submodule.mem_one]
  exact ⟨fun hf ↦ ⟨⟨f, hf⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩

/-- If a unit `e` transforms by `g • e = (c g)⁻¹ * e`, then the twisted invariants are the
invariant multiples of `e`. In particular this applies to `e = u⁻¹` when `c g = g • u / u`. -/
theorem twistedInvariants_eq_span_singleton {e : Rˣ}
    (he : ∀ g : G, g • (e : R) = ((c g)⁻¹ : Rˣ) * e) :
    twistedInvariants c = Submodule.span (FixedPoints.subring R G) {(e : R)} := by
  ext f
  rw [Submodule.mem_span_singleton, mem_twistedInvariants]
  constructor
  · intro hf
    refine ⟨⟨(e⁻¹ : Rˣ) * f, fun g ↦ ?_⟩, ?_⟩
    swap
    · rw [Subring.smul_def, smul_eq_mul, mul_right_comm, Units.inv_mul, one_mul]
    have hinv : g • ((e⁻¹ : Rˣ) : R) * (((c g)⁻¹ : Rˣ) * e) = 1 := by
      rw [← he, ← smul_mul', Units.inv_mul, smul_one]
    calc g • (((e⁻¹ : Rˣ) : R) * f) = g • ((e⁻¹ : Rˣ) : R) * (((c g)⁻¹ : Rˣ) * f) := by
          rw [smul_mul', hf]
      _ = g • ((e⁻¹ : Rˣ) : R) * (((c g)⁻¹ : Rˣ) * e) * ((e⁻¹ : Rˣ) * f) := by
          rw [mul_assoc, mul_assoc, ← mul_assoc (e : R), Units.mul_inv, one_mul]
      _ = ((e⁻¹ : Rˣ) : R) * f := by rw [hinv, one_mul]
  · rintro ⟨a, rfl⟩ g
    rw [Subring.smul_def, smul_eq_mul, smul_mul', a.property g, he, mul_left_comm]

end Defs

section Inflation

/-! ### Change of level -/

variable {A B C G H : Type*} [CommRing A] [CommRing B] [CommRing C] [Monoid G] [Monoid H]
  [MulSemiringAction G C] [MulSemiringAction H B] [Algebra A B] [Algebra A C]
  {q : G →* H} {i : B →ₐ[A] C} {c : G → Cˣ} {c₀ : H → Bˣ} {u : Cˣ}

/-- Dividing a `c₀`-twisted invariant of `B` by `u` gives a `c`-twisted invariant of `C`. -/
private theorem mul_inv_mem_twistedInvariants (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g))) {w : B}
    (hw : w ∈ twistedInvariants c₀) : i w * ((u⁻¹ : Cˣ) : C) ∈ twistedInvariants c := by
  rw [mem_twistedInvariants_iff_mul_smul_eq] at hw ⊢
  intro g
  have hgu : g • (u : C) * g • ((u⁻¹ : Cˣ) : C) = 1 := by
    rw [← smul_mul', Units.mul_inv, smul_one]
  have hgw : i (c₀ (q g)) * g • i w = i w := by rw [← hequiv, ← map_mul, hw]
  rw [smul_mul']
  linear_combination (-((c g : C) * g • i w * g • ((u⁻¹ : Cˣ) : C))) * Units.mul_inv u +
    (g • i w * g • ((u⁻¹ : Cˣ) : C) * ((u⁻¹ : Cˣ) : C)) * hc g +
    (i (c₀ (q g)) * g • i w * ((u⁻¹ : Cˣ) : C)) * hgu + ((u⁻¹ : Cˣ) : C) * hgw

/-- Every `c`-twisted invariant of `C` becomes, after multiplication by `u`, the image of a
`c₀`-twisted invariant of `B`. -/
private theorem exists_mem_twistedInvariants_eq_mul (hq : Function.Surjective q)
    (hi : Function.Injective i) (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hfixed : ∀ z : C, (∀ g, q g = 1 → g • z = z) → ∃ b, i b = z)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g))) {z : C}
    (hz : z ∈ twistedInvariants c) : ∃ w ∈ twistedInvariants c₀, i w = z * u := by
  rw [mem_twistedInvariants_iff_mul_smul_eq] at hz
  -- Translating `z * u` by `g` multiplies it by `(i (c₀ (q g)))⁻¹`.
  have key (g : G) : i (c₀ (q g)) * g • (z * u) = z * u := by
    rw [smul_mul']
    linear_combination (-(g • z)) * hc g + (u : C) * hz g
  -- At `g = 1` this says that `i (c₀ 1)` fixes `z * u`, so the kernel of `q` fixes `z * u`.
  have h1 : i (c₀ 1) * (z * u) = z * u := by simpa using key 1
  obtain ⟨w, hw⟩ := hfixed (z * u) fun g hg ↦ by
    have hu : IsUnit (i (c₀ 1)) := (c₀ 1).isUnit.map i
    exact hu.mul_left_cancel ((hg ▸ key g).trans h1.symm)
  refine ⟨w, (mem_twistedInvariants_iff_mul_smul_eq).mpr fun h ↦ hi ?_, hw⟩
  obtain ⟨g, rfl⟩ := hq h
  rw [map_mul, hequiv, hw, key]

variable [SMul A (FixedPoints.subring B H)] [SMul A (FixedPoints.subring C G)]
  [IsScalarTower A (FixedPoints.subring B H) B] [IsScalarTower A (FixedPoints.subring C G) C]

variable (A) in
/-- Division by `u`, from the `c₀`-twisted invariants of `B` to the `c`-twisted invariants
of `C`. -/
private noncomputable def divMap (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g))) :
    (twistedInvariants c₀).restrictScalars A →ₗ[A] (twistedInvariants c).restrictScalars A where
  toFun w := ⟨i w * ((u⁻¹ : Cˣ) : C), mul_inv_mem_twistedInvariants hequiv hc w.property⟩
  map_add' w w' := Subtype.ext <| by simp [add_mul]
  map_smul' a w := Subtype.ext <| by simp [map_smul]

private theorem coe_divMap_apply (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g)))
    (w : (twistedInvariants c₀).restrictScalars A) :
    (divMap A hequiv hc w : C) = i w * ((u⁻¹ : Cˣ) : C) := rfl

private theorem bijective_divMap (hq : Function.Surjective q)
    (hi : Function.Injective i) (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hfixed : ∀ z : C, (∀ g, q g = 1 → g • z = z) → ∃ b, i b = z)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g))) :
    Function.Bijective (divMap A hequiv hc) := by
  refine ⟨fun w w' h ↦ Subtype.ext <| hi ?_, fun z ↦ ?_⟩
  · have h' := congrArg (fun z : (twistedInvariants c).restrictScalars A ↦ (z : C) * u) h
    simpa [coe_divMap_apply] using h'
  · obtain ⟨w, hw, hwz⟩ := exists_mem_twistedInvariants_eq_mul hq hi hequiv hfixed hc z.property
    exact ⟨⟨w, hw⟩, Subtype.ext <| by simp [coe_divMap_apply, hwz]⟩

variable (A) in
/-- **Change of level for twisted invariants.** Let `q : G →* H` be surjective and let
`i : B → C` be an injective equivariant map whose image is the fixed ring of the kernel of `q`.
If `c g * u = g • u * i (c₀ (q g))` for a unit `u` of `C`, then multiplication by `u` identifies
the `c`-twisted invariants of `C` with the `c₀`-twisted invariants of `B`, linearly over any
ring `A` acting compatibly through both fixed rings. Neither `c` nor `c₀` needs to be a
cocycle. -/
noncomputable def twistedInvariantsInflationEquiv (hq : Function.Surjective q)
    (hi : Function.Injective i) (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hfixed : ∀ z : C, (∀ g, q g = 1 → g • z = z) → ∃ b, i b = z)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g))) :
    (twistedInvariants c).restrictScalars A ≃ₗ[A] (twistedInvariants c₀).restrictScalars A :=
  (LinearEquiv.ofBijective _ (bijective_divMap hq hi hequiv hfixed hc)).symm

/-- The inverse comparison is division by `u`. -/
@[simp]
theorem coe_twistedInvariantsInflationEquiv_symm_apply (hq : Function.Surjective q)
    (hi : Function.Injective i) (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hfixed : ∀ z : C, (∀ g, q g = 1 → g • z = z) → ∃ b, i b = z)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g)))
    (w : (twistedInvariants c₀).restrictScalars A) :
    ((twistedInvariantsInflationEquiv A hq hi hequiv hfixed hc).symm w : C) =
      i w * ((u⁻¹ : Cˣ) : C) := by
  simp [twistedInvariantsInflationEquiv, coe_divMap_apply]

/-- The change-of-level comparison is multiplication by `u`. -/
@[simp]
theorem apply_twistedInvariantsInflationEquiv_apply (hq : Function.Surjective q)
    (hi : Function.Injective i) (hequiv : ∀ g b, i (q g • b) = g • i b)
    (hfixed : ∀ z : C, (∀ g, q g = 1 → g • z = z) → ∃ b, i b = z)
    (hc : ∀ g, (c g : C) * u = g • (u : C) * i (c₀ (q g)))
    (z : (twistedInvariants c).restrictScalars A) :
    i (twistedInvariantsInflationEquiv A hq hi hequiv hfixed hc z) = z * u := by
  have h := congrArg Subtype.val
    ((twistedInvariantsInflationEquiv A hq hi hequiv hfixed hc).symm_apply_apply z)
  rw [coe_twistedInvariantsInflationEquiv_symm_apply] at h
  rw [← h, Units.inv_mul_cancel_right]

end Inflation

section Line

/-! ### Finite-level lines -/

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]

/-- The free module `B` with the semilinear action `g • f = c g * g • f` of a cocycle `c`. -/
private def TwistedLine (c : G → Bˣ) (_hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    Type _ :=
  B

namespace TwistedLine

variable {c : G → Bˣ} {hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)}

private instance : AddCommGroup (TwistedLine c hc) := inferInstanceAs (AddCommGroup B)

private instance : Module B (TwistedLine c hc) := inferInstanceAs (Module B B)

private instance : Module (FixedPoints.subring B G) (TwistedLine c hc) :=
  inferInstanceAs (Module (FixedPoints.subring B G) B)

private instance : IsScalarTower (FixedPoints.subring B G) B (TwistedLine c hc) :=
  inferInstanceAs (IsScalarTower (FixedPoints.subring B G) B B)

/-- The identification of the twisted line with `B`. -/
private def equiv : TwistedLine c hc ≃ₗ[B] B := LinearEquiv.refl B B

/-- Invariant scalars act on the twisted line by multiplication. -/
private theorem equiv_smul_fixedPoints (a : FixedPoints.subring B G) (f : TwistedLine c hc) :
    equiv (a • f) = (a : B) * equiv f := rfl

/-- A cocycle is trivial at the identity. -/
private theorem cocycle_one {c : G → Bˣ} (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    c 1 = 1 := by
  have h := hc 1 1
  rw [one_smul, mul_one] at h
  exact Units.ext (by simpa using (c 1).isUnit.mul_left_cancel (h.symm.trans (mul_one _).symm))

private instance : SMul G (TwistedLine c hc) where
  smul g f := equiv.symm ((c g : B) * g • equiv f)

private theorem equiv_smul (g : G) (f : TwistedLine c hc) :
    equiv (g • f) = (c g : B) * g • equiv f := rfl

private instance : DistribMulAction G (TwistedLine c hc) where
  smul := (· • ·)
  one_smul f := equiv.injective <| by
    rw [equiv_smul, cocycle_one hc, Units.val_one, one_mul, one_smul]
  mul_smul g h f := equiv.injective <| by
    rw [equiv_smul, equiv_smul, equiv_smul, smul_mul', mul_smul, hc, mul_assoc]
  smul_zero g := equiv.injective <| by rw [equiv_smul, map_zero, smul_zero, mul_zero]
  smul_add g f f' := equiv.injective <| by
    rw [equiv_smul, map_add, map_add, smul_add, mul_add, equiv_smul, equiv_smul]

private instance : SMulDistribClass G B (TwistedLine c hc) where
  smul_distrib_smul g b f := equiv.injective <| by
    simp only [equiv_smul, map_smul, smul_eq_mul, smul_mul']
    ring

private instance : SMulCommClass G (FixedPoints.subring B G) (TwistedLine c hc) where
  smul_comm g a f := equiv.injective <| by
    rw [equiv_smul, equiv_smul_fixedPoints, equiv_smul_fixedPoints, equiv_smul, smul_mul',
      a.property g, mul_left_comm]

/-- The invariants of the twisted line are the twisted invariants. -/
private theorem mem_invariants_iff {f : TwistedLine c hc} :
    f ∈ (Representation.ofDistribMulAction (FixedPoints.subring B G) G
      (TwistedLine c hc)).invariants ↔ equiv f ∈ twistedInvariants c := by
  rw [Representation.mem_invariants, mem_twistedInvariants_iff_mul_smul_eq]
  refine forall_congr' fun g ↦ ?_
  rw [Representation.ofDistribMulAction_apply_apply, ← equiv_smul, equiv.injective.eq_iff]

/-- The invariants of the twisted line, identified with the twisted invariants. -/
private def invariantsEquiv :
    (Representation.ofDistribMulAction (FixedPoints.subring B G) G
      (TwistedLine c hc)).invariants ≃ₗ[FixedPoints.subring B G] twistedInvariants c where
  toFun f := ⟨equiv f.val, mem_invariants_iff.mp f.property⟩
  invFun f := ⟨equiv.symm f.val, mem_invariants_iff.mpr (by simp [f.property])⟩
  map_add' f f' := Subtype.ext (map_add equiv _ _)
  map_smul' a f := Subtype.ext (equiv_smul_fixedPoints a f.val)
  left_inv f := Subtype.ext (equiv.symm_apply_apply _)
  right_inv f := Subtype.ext (equiv.apply_symm_apply _)

private theorem equiv_coe_invariantsEquiv_symm (f : twistedInvariants c) :
    equiv ((invariantsEquiv (hc := hc)).symm f : TwistedLine c hc) = f :=
  equiv.apply_symm_apply _

end TwistedLine

variable [Finite G] {c : G → Bˣ}

/-- For a free action of a finite group and a cocycle `c`, the multiplication map
`B ⊗[Bᴳ] (twistedInvariants c) → B` is bijective. -/
private theorem bijective_liftBaseChange_subtype_twistedInvariants
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    Function.Bijective ((twistedInvariants c).subtype.liftBaseChange B) := by
  let e : B ⊗[FixedPoints.subring B G] twistedInvariants c ≃ₗ[B] B :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (TwistedLine.invariantsEquiv (hc := hc)).symm).trans
      ((MulSemiringAction.baseChangeInvariantsEquiv _ B G (TwistedLine c hc) hG).trans
        TwistedLine.equiv)
  have h : (twistedInvariants c).subtype.liftBaseChange B = e.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul b f =>
      rw [LinearMap.liftBaseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
        MulSemiringAction.baseChangeInvariantsEquiv_tmul, map_smul,
        TwistedLine.equiv_coe_invariantsEquiv_symm, LinearEquiv.refl_apply,
        Submodule.subtype_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [h]
  exact e.bijective

variable (c) in
/-- **Descent of the twisted line.** For a free action of a finite group `G` on `B`, so that `B`
is a finite étale `G`-torsor over `Bᴳ`, and a cocycle `c (g * h) = c g * g • c h`, the twisted
invariants descend the free line: `B ⊗[Bᴳ] (twistedInvariants c) ≃ₗ[B] B`, `b ⊗ f ↦ b * f`.
No hypothesis on the order of `G` is made. -/
noncomputable def baseChangeTwistedInvariantsEquiv
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    B ⊗[FixedPoints.subring B G] twistedInvariants c ≃ₗ[B] B :=
  .ofBijective _ (bijective_liftBaseChange_subtype_twistedInvariants hG hc)

/-- The descent isomorphism of the twisted line is multiplication. -/
@[simp]
theorem baseChangeTwistedInvariantsEquiv_tmul
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) (b : B) (f : twistedInvariants c) :
    baseChangeTwistedInvariantsEquiv c hG hc (b ⊗ₜ f) = b * f := by
  simp [baseChangeTwistedInvariantsEquiv]

/-- For a free action of a finite group, the twisted invariants of a cocycle form a finite
module over the fixed subring. -/
theorem finite_twistedInvariants
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    Module.Finite (FixedPoints.subring B G) (twistedInvariants c) := by
  have := MulSemiringAction.faithfullyFlat (R := FixedPoints.subring B G) hG
  have : Module.Finite B (B ⊗[FixedPoints.subring B G] twistedInvariants c) :=
    .equiv (baseChangeTwistedInvariantsEquiv c hG hc).symm
  exact .of_finite_tensorProduct_of_faithfullyFlat B

/-- For a free action of a finite group, the twisted invariants of a cocycle form a projective
module over the fixed subring. -/
theorem projective_twistedInvariants
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    Module.Projective (FixedPoints.subring B G) (twistedInvariants c) := by
  have := Fintype.ofFinite G
  have : Module.Projective B (B ⊗[FixedPoints.subring B G] twistedInvariants c) :=
    .of_equiv (baseChangeTwistedInvariantsEquiv c hG hc).symm
  obtain ⟨t, ht⟩ := MulSemiringAction.exists_sum_smul_eq_one hG
  refine .of_projective_tensorProduct_of_retraction (S := B)
    ⟨MulSemiringAction.traceCoord G t, FaithfulSMul.algebraMap_injective _ B ?_⟩
  simp [MulSemiringAction.algebraMap_traceCoord, ht]

/-- **Finite-level character lines.** For a free action of a finite group, the twisted
invariants of a cocycle have rank one at every prime of the fixed subring. -/
theorem rankAtStalk_twistedInvariants
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (hc : ∀ g h, (c (g * h) : B) = c g * g • (c h : B)) :
    Module.rankAtStalk (R := FixedPoints.subring B G) (twistedInvariants c) = 1 := by
  have := MulSemiringAction.faithfullyFlat (R := FixedPoints.subring B G) hG
  have := finite_twistedInvariants hG hc
  have := projective_twistedInvariants hG hc
  ext p
  obtain ⟨P, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := FixedPoints.subring B G) (B := B) p
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨P⟩
  rw [Pi.one_apply, ← Module.rankAtStalk_baseChange,
    Module.rankAtStalk_eq_of_equiv (baseChangeTwistedInvariantsEquiv c hG hc)]
  simp

end Line

end TauCeti
