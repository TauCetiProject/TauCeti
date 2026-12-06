/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic

/-!
# The ring `R[x, y₀, y₁, …]/(x yᵢ)ᵢ`

For a commutative ring `R`, the quotient `TauCeti.XYQuotient R` of `R[x, y₀, y₁, …]`, modeled as
`MvPolynomial (Option ℕ) R` with `x = X none` and `yᵢ = X (some i)`, by the relations
`TauCeti.xyRelations R` spanned by the `x yᵢ`, is the standard example of a ring in which the
annihilator of an element is not finitely generated (Stacks, Section 10.90, Tag 05CU).

The annihilator of `x` contains every `yᵢ`. For nontrivial `R` it is not finitely generated:
finitely many of its elements involve only finitely many `yᵢ`, and sending those `yᵢ` and `x` to
`0` and every other `yᵢ` to `1` kills them but not the remaining `yᵢ`. Here it is used that an
element killed by `x` has constant term `0`, as one sees in `R[x]` after sending every `yᵢ` to `0`,
where `x` is monic.

## Main results

* `TauCeti.XYQuotient.lift` and `TauCeti.XYQuotient.ringHom_ext`: the universal property, with
  the defining relation `TauCeti.XYQuotient.x_mul_y`.
* `TauCeti.XYQuotient.not_fg_torsionBy_x`: the `x`-torsion submodule is not finitely generated.
* `TauCeti.XYQuotient.not_fg_ker_mulLeft_x`: so neither is the kernel of multiplication by `x`.
-/

public section

namespace TauCeti

open MvPolynomial

universe u

variable (R : Type u) [CommRing R]

/-- The relations `x yᵢ` of `R[x, y₀, y₁, …]`, with `x = X none` and `yᵢ = X (some i)`. -/
noncomputable abbrev xyRelations : Ideal (MvPolynomial (Option ℕ) R) :=
  Ideal.span (Set.range fun i : ℕ ↦ X none * X (some i))

/-- The ring `R[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
abbrev XYQuotient : Type u := MvPolynomial (Option ℕ) R ⧸ xyRelations R

namespace XYQuotient

/-- The class of `x` in `R[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
noncomputable abbrev x : XYQuotient R := Ideal.Quotient.mk (xyRelations R) (X none)

/-- The class of `yᵢ` in `R[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
noncomputable abbrev y (i : ℕ) : XYQuotient R := Ideal.Quotient.mk (xyRelations R) (X (some i))

/-- The defining relation `x yᵢ = 0`. -/
theorem x_mul_y (i : ℕ) : x R * y R i = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- **The universal property**: values of `x` and the `yᵢ` in an `R`-algebra `S` with
`x yᵢ = 0` define a ring hom from `R[x, y₀, y₁, …]/(x yᵢ)ᵢ`, evaluating polynomials there. -/
noncomputable def lift {S : Type*} [CommRing S] [Algebra R S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) : XYQuotient R →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap R S) f) fun _ hg ↦ RingHom.mem_ker.1 <|
    (Ideal.span_le (I := RingHom.ker _)).2 (by rintro _ ⟨i, rfl⟩; simp [hf]) hg

@[simp]
theorem lift_mk {S : Type*} [CommRing S] [Algebra R S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) (p : MvPolynomial (Option ℕ) R) :
    lift R f hf (Ideal.Quotient.mk _ p) = eval₂Hom (algebraMap R S) f p :=
  Ideal.Quotient.lift_mk _ _ _

theorem lift_x {S : Type*} [CommRing S] [Algebra R S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) : lift R f hf (x R) = f none := by
  simp

theorem lift_y {S : Type*} [CommRing S] [Algebra R S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) (i : ℕ) : lift R f hf (y R i) = f (some i) := by
  simp

theorem lift_algebraMap {S : Type*} [CommRing S] [Algebra R S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) (r : R) :
    lift R f hf (algebraMap R (XYQuotient R) r) = algebraMap R S r :=
  (lift_mk R f hf (C r)).trans (eval₂Hom_C _ _ r)

variable {R} in
/-- Ring homs out of `R[x, y₀, y₁, …]/(x yᵢ)ᵢ` agreeing on `R`, on `x` and on every `yᵢ` are
equal. -/
theorem ringHom_ext {S : Type*} [Semiring S] {f g : XYQuotient R →+* S}
    (hC : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r)) (hx : f (x R) = g (x R))
    (hy : ∀ i, f (y R i) = g (y R i)) : f = g :=
  Ideal.Quotient.ringHom_ext <| MvPolynomial.ringHom_ext hC fun v ↦ by
    cases v
    exacts [hx, hy _]

/-- The constant term, sending `x` and every `yᵢ` to `0`. -/
private noncomputable abbrev constantCoeff : XYQuotient R →+* R :=
  lift R (fun _ ↦ 0) fun _ ↦ zero_mul 0

/-- An element killed by `x` has constant term `0`. -/
private theorem constantCoeff_eq_zero_of_mul_eq_zero (g : XYQuotient R) (hg : x R * g = 0) :
    constantCoeff R g = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  -- Send `x` to `X` and every `yᵢ` to `0` in `R[X]`; `X` is monic, so it kills only `0`.
  let f : Option ℕ → Polynomial R := fun v ↦ if v = none then .X else 0
  have hfx : f none = .X := by simp [f]
  have hρ : eval₂Hom (algebraMap R (Polynomial R)) f g = 0 := by
    have := congr(lift R f (fun _ ↦ by simp [f]) $hg)
    rwa [map_mul, map_zero, lift_mk, lift_mk, eval₂Hom_X', hfx,
      Polynomial.monic_X.mul_right_eq_zero_iff] at this
  have h : (Polynomial.evalRingHom 0).comp (eval₂Hom (algebraMap R (Polynomial R)) f) =
      eval₂Hom (algebraMap R R) fun _ ↦ 0 :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun v ↦ by cases v <;> simp [f]
  rw [constantCoeff, lift_mk, ← h, RingHom.comp_apply, hρ, map_zero]

variable [Nontrivial R]

/-- **The `x`-torsion of `R[x, y₀, y₁, …]/(x yᵢ)ᵢ` is not finitely generated**, for a nontrivial
commutative ring `R`. -/
theorem not_fg_torsionBy_x : ¬ (Submodule.torsionBy (XYQuotient R) (XYQuotient R) (x R)).FG := by
  classical
  set K := Submodule.torsionBy (XYQuotient R) (XYQuotient R) (x R)
  have hK (g : XYQuotient R) : g ∈ K ↔ x R * g = 0 := by
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul]
  rintro ⟨s, hs⟩
  choose G hG using fun g : XYQuotient R ↦ Ideal.Quotient.mk_surjective g
  -- The variables occurring in lifts of the generators, together with `x`.
  let V : Finset (Option ℕ) := insert none (s.biUnion fun g ↦ (G g).vars)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (V.preimage some (Option.some_injective _).injOn)
  let ψ := lift R (S := R) (fun v ↦ if v ∈ V then (0 : R) else 1) fun _ ↦ by simp [V]
  -- `ψ` agrees with the constant term on each generator, so it kills the annihilator of `x`.
  have hle : K ≤ RingHom.ker ψ := by
    rw [← hs, Submodule.span_le]
    intro g hg
    have hg' := (hK g).1 (hs ▸ Submodule.subset_span hg)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← constantCoeff_eq_zero_of_mul_eq_zero R g hg', ← hG g]
    simp only [ψ, constantCoeff, lift_mk]
    -- Both sides evaluate `G g`, at points that agree on its variables.
    refine hom_congr_vars (RingHom.ext fun _ ↦ by simp) (fun v hv _ ↦ ?_) rfl
    have hv' : ∃ a ∈ s, v ∈ (G a).vars := ⟨g, hg, hv⟩
    simp only [V, Finset.mem_insert, Finset.mem_biUnion]
    simp [hv']
  -- But `yₙ` is killed by `x`, and `ψ yₙ = 1`.
  have hy : y R n ∈ K := (hK _).2 (x_mul_y R n)
  have := RingHom.mem_ker.1 (hle hy)
  exact hn (Finset.mem_preimage.2 (by simpa [ψ] using this))

/-- **The annihilator of `x` in `R[x, y₀, y₁, …]/(x yᵢ)ᵢ` is not finitely generated**, as the
kernel of multiplication by `x`, for a nontrivial commutative ring `R`. -/
theorem not_fg_ker_mulLeft_x : ¬ (LinearMap.ker (LinearMap.mulLeft (XYQuotient R) (x R))).FG := by
  have h : LinearMap.ker (LinearMap.mulLeft (XYQuotient R) (x R)) =
      Submodule.torsionBy (XYQuotient R) (XYQuotient R) (x R) := by
    ext g
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, Submodule.mem_torsionBy_iff, smul_eq_mul]
  exact h ▸ not_fg_torsionBy_x R

end XYQuotient

end TauCeti
