/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent
import TauCeti.FieldTheory.IntermediateField.Adjoin.SubmoduleRelation
import TauCeti.FieldTheory.IsAlgClosed.Embedding
import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex
import TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.OfAlgEquiv
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# Semilinear descent from a finitely generated extension

Let `E` be a field of characteristic zero and `Ω` an algebraically closed extension of `E` of
infinite transcendence degree, for instance `ℂ` over a number field. Let `ρ` be a semilinear
representation of `Gal(Ω/E)`, the group of all automorphisms of `Ω` over `E`, on an `Ω`-vector space
`V`. If there is a finitely generated extension `L / E` in `Ω` such that the vectors fixed by the
automorphisms over `L` span `V`, then already the vectors fixed by all of `Gal(Ω/E)` span `V`, and
`Ω ⊗[E] V^Gal(Ω/E) → V` is bijective. So a semilinear system which is split over some finitely
generated extension of `E` is split over `E`. There is no dimension restriction on `V`. For an
`Ω`-algebra with a semilinear action by ring automorphisms, the fixed points are an `E`-form.

The extension `L` has to be the same for all vectors, and `Ω / E` must have infinite transcendence
degree. The Kähler differentials of `Ω / E` are spanned by the differentials `dt`, and `dt` is fixed
by the automorphisms over `E(t)`, but no nonzero differential is invariant under all automorphisms.
If `Ω / E` has transcendence degree one and `t` is transcendental, this space is `Ω dt`, and the
single field `L = E(t)` works for all vectors.

## Main results

* `TauCeti.GaloisDescent.span_invariants_eq_top_of_fg`: if the vectors fixed by the automorphisms
  over a finitely generated `L / E` span `V`, so do the invariant vectors.
* `TauCeti.GaloisDescent.span_invariants_eq_top_iff_exists_fg`: this characterizes the semilinear
  representations spanned by their invariant vectors.
* `TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_fg`: then `V` is the scalar
  extension of its space of invariant vectors.
* `MonoidHom.isBaseChange_fixedSubalgebra_of_fg`: the version for algebras.

## Proof

Adjoin the generators of `L` one at a time, so that it suffices to pass from `K(x)` to `K`. If `x`
is algebraic over `K`, the automorphisms over `K(x)` have finite index in those over `K`, and this
is `TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`.

Let `x = t` be transcendental over `K`. Choose a basis `b` of `V` of vectors fixed over `K(t)`, let
`w` be fixed over `K(t)`, take `s` transcendental over `K(t)` and an automorphism `σ` over `K` with
`σ t = s`. The vector `σ w` is fixed over `K(s)`, so its coordinates lie in `K(t, s)`, and clearing
denominators gives `d(s) • σ w = U(s)`, where `d` is a polynomial over `K(t)` and `U` is a
polynomial function whose coefficients are vectors fixed over `K(t)`. An automorphism over `K(s)`
which moves `t` to an independent element fixes `σ w`, so it relates `d` and `U` to their conjugates
by an identity at `s`. As `s` is transcendental this is an identity of polynomials, and at a point
`c` of `K` with `d(c) ≠ 0` it says that `d(c)⁻¹ • U(c)` is fixed over `K`. Finally, `U(s)` lies in
the span of the values of `U` at infinitely many points of `K`.

## References

* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), 203–208, Theorem 1.1
  and Corollary 1.2, for the corresponding statement on quasi-projective varieties.
* A. Weil, *The field of definition of a variety*, Amer. J. Math. 78 (1956), 509–524.
-/

public section

open IntermediateField Cardinal Polynomial

namespace TauCeti.GaloisDescent

section Polynomial

variable {Ω V : Type*} [Field Ω] [AddCommGroup V] [Module Ω V]

/-- The polynomial functions `Ω → V`, spanned by the functions `x ↦ p(x) • v`. -/
private def polyFun (Ω V : Type*) [Field Ω] [AddCommGroup V] [Module Ω V] : Submodule Ω (Ω → V) :=
  Submodule.span Ω (Set.range fun q : Ω[X] × V ↦ fun x ↦ q.1.eval x • q.2)

private theorem eval_smul_mem_polyFun (p : Ω[X]) (v : V) :
    (fun x ↦ p.eval x • v) ∈ polyFun Ω V :=
  Submodule.subset_span ⟨(p, v), rfl⟩

/-- The product of a polynomial and a polynomial function is a polynomial function. -/
private theorem polyFun_smul (d : Ω[X]) {f : Ω → V} (hf : f ∈ polyFun Ω V) :
    (fun x ↦ d.eval x • f x) ∈ polyFun Ω V := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    simpa [mul_smul] using eval_smul_mem_polyFun (d * p) v
  | zero => simp only [Pi.zero_apply, smul_zero]; exact zero_mem _
  | add f g _ _ hf hg => simpa [smul_add, Pi.add_def] using add_mem hf hg
  | smul a f _ hf => simpa [smul_comm _ a, Pi.smul_def] using Submodule.smul_mem _ a hf

/-- A linear form takes a polynomial function to a polynomial. -/
private theorem polyFun_dual {f : Ω → V} (hf : f ∈ polyFun Ω V) (φ : V →ₗ[Ω] Ω) :
    ∃ p : Ω[X], ∀ x, φ (f x) = p.eval x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    exact ⟨p * C (φ v), by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, by simp [hp, hq]⟩
  | smul a f _ hf =>
    obtain ⟨p, hp⟩ := hf
    exact ⟨C a * p, by simp [hp]⟩

/-- A polynomial function with infinitely many values in a subspace takes all its values in it. -/
private theorem polyFun_mem {f : Ω → V} (hf : f ∈ polyFun Ω V) (W : Submodule Ω V)
    {S : Set Ω} (hS : S.Infinite) (hW : ∀ x ∈ S, f x ∈ W) (x : Ω) : f x ∈ W := by
  by_contra hx
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨p, hp⟩ := polyFun_dual hf φ
  have h0 : p = 0 := p.eq_zero_of_infinite_isRoot <| hS.mono fun y hy ↦ by
    simpa [hp] using hφ (hW y hy)
  exact hφx (by simp [hp, h0])

end Polynomial

section Descent

variable {E Ω V : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [AddCommGroup V] [Module E V] [Module Ω V] {ρ : Representation E Gal(Ω/E) V}

/-- The vectors fixed by the automorphisms of `Ω` over `K`. -/
private noncomputable def fixedBy (ρ : Representation E Gal(Ω/E) V) (K : IntermediateField E Ω) :
    Submodule E V :=
  Representation.invariants (ρ.comp K.fixingSubgroup.subtype)

omit [Module Ω V] in
private theorem mem_fixedBy {K : IntermediateField E Ω} {v : V} :
    v ∈ fixedBy ρ K ↔ ∀ g ∈ K.fixingSubgroup, ρ g v = v := by
  simp [fixedBy, Representation.mem_invariants]

omit [Module Ω V] in
private theorem fixedBy_mono {K K' : IntermediateField E Ω} (h : K ≤ K') :
    fixedBy ρ K ≤ fixedBy ρ K' := fun _ hv ↦
  mem_fixedBy.mpr fun g hg ↦ mem_fixedBy.mp hv g (fixingSubgroup_antitone h hg)

/-- The conjugate of a polynomial function by an automorphism is a polynomial function. -/
private theorem polyFun_twist (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    (g : Gal(Ω/E)) {f : Ω → V} (hf : f ∈ polyFun Ω V) :
    (fun x ↦ ρ g (f (g⁻¹ x))) ∈ polyFun Ω V := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨p, v⟩, rfl⟩ := hf
    simpa [hsemi, smul_eval, AlgEquiv.smul_def] using eval_smul_mem_polyFun (g • p) (ρ g v)
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add f f' _ _ hf hf' => simpa [Pi.add_def] using add_mem hf hf'
  | smul a f _ hf => simpa [hsemi, Pi.smul_def] using Submodule.smul_mem _ (g a) hf

/-- The span of the vectors fixed over `K` is stable under the automorphisms over `K`. -/
private theorem apply_mem_span_fixedBy
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {g : Gal(Ω/E)} (hg : g ∈ K.fixingSubgroup) {v : V}
    (hv : v ∈ Submodule.span Ω (fixedBy ρ K : Set V)) :
    ρ g v ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  induction hv using Submodule.span_induction with
  | mem v hv => rw [mem_fixedBy.mp hv g hg]; exact Submodule.subset_span hv
  | zero => simp
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul a v _ hv => rw [hsemi]; exact Submodule.smul_mem _ _ hv

/-- In a basis of vectors fixed over `K`, a vector fixed over `K` has coordinates in `K`. -/
private theorem repr_mem [IsAlgClosed Ω] [CharZero E]
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {ι : Type*} (b : Module.Basis ι Ω V)
    (hb : ∀ i, b i ∈ fixedBy ρ K) {v : V} (hv : v ∈ fixedBy ρ K) (i : ι) : b.repr v i ∈ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨a, ha⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := K) (b.repr v i)).2
    fun τ ↦ by
      have hτ := K.restrictScalars_mem_fixingSubgroup τ
      have h : v = (b.repr v).sum fun i a ↦ τ a • b i := by
        conv_lhs => rw [← mem_fixedBy.mp hv _ hτ, ← b.linearCombination_repr v,
          Finsupp.linearCombination_apply, map_finsuppSum]
        exact Finsupp.sum_congr fun j _ ↦ by rw [hsemi, mem_fixedBy.mp (hb j) _ hτ]; rfl
      conv_rhs => rw [h]
      classical simp [Finsupp.sum, Finsupp.single_apply]
  exact ha ▸ a.property

/-- The field `K(t)`, as an intermediate field of `Ω / E`. -/
private def adj (K : IntermediateField E Ω) (t : Ω) : IntermediateField E Ω :=
  K⟮t⟯.restrictScalars E

private theorem le_adj (K : IntermediateField E Ω) (t : Ω) : K ≤ adj K t := by
  rw [adj, restrictScalars_adjoin_eq_sup]; exact le_sup_left

private theorem mem_adj (K : IntermediateField E Ω) (t : Ω) : t ∈ adj K t :=
  mem_adjoin_simple_self K t

private theorem fg_adj {K : IntermediateField E Ω} (hK : K.FG) (t : Ω) : (adj K t).FG := by
  rw [adj, restrictScalars_adjoin_eq_sup]
  exact fg_sup hK (fg_adjoin_of_finite (Set.finite_singleton t))

private theorem mem_fixingSubgroup_adj {K : IntermediateField E Ω} {t : Ω} {g : Gal(Ω/E)} :
    g ∈ (adj K t).fixingSubgroup ↔ g ∈ K.fixingSubgroup ∧ g t = t := by
  rw [adj, restrictScalars_adjoin_eq_sup, fixingSubgroup_sup, Subgroup.mem_inf,
    fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

/-- If `τ` fixes `K` and `g` fixes `K(τ t)`, then `τ⁻¹ g τ` fixes `K(t)`. -/
private theorem conj_mem_fixingSubgroup_adj {K : IntermediateField E Ω} {t r : Ω}
    {τ g : Gal(Ω/E)} (hτ : τ ∈ K.fixingSubgroup) (hτt : τ t = r) (hg : g ∈ K.fixingSubgroup)
    (hgr : g r = r) : τ⁻¹ * g * τ ∈ (adj K t).fixingSubgroup := by
  refine mem_fixingSubgroup_adj.2 ⟨mul_mem (mul_mem (inv_mem hτ) hg) hτ, ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτt, hgr, ← hτt]
  simp

private theorem adj_le {K L : IntermediateField E Ω} (h : K ≤ L) {t : Ω} (ht : t ∈ L) :
    adj K t ≤ L := by
  rw [adj, restrictScalars_adjoin_eq_sup, sup_le_iff, adjoin_simple_le_iff]
  exact ⟨h, ht⟩

private theorem transc_comm {K : IntermediateField E Ω} {s t : Ω} (ht : Transcendental K t)
    (hs : Transcendental (adj K t) s) : Transcendental (adj K s) t :=
  ht.adjoin_simple_comm hs

private theorem transc_mono {K L : IntermediateField E Ω} (h : K ≤ L) {s : Ω}
    (hs : Transcendental L s) : Transcendental K s := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K L Ω := .of_algebraMap_eq fun _ ↦ rfl
  exact hs.restrictScalars (IntermediateField.inclusion h).injective

/-- Let `d` and `U` be a polynomial and a polynomial function with coefficients fixed over `K(t)`,
and `y` a vector with `d(s) • y = U(s)`. Let `τ` be an automorphism over `K` fixing `s` and `y`,
such that `s` is transcendental over `K(t, τ t)`. Then `τ` fixes `d(c)⁻¹ • U(c)` for `c ∈ K`. -/
private theorem apply_eq_of_moves [IsAlgClosed Ω] [CharZero E]
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {s t r c : Ω} {τ : Gal(Ω/E)} (hτ : τ ∈ K.fixingSubgroup)
    (hτs : τ s = s) (hτt : τ t = r) (hs : Transcendental (adj (adj K t) r) s)
    {d : Ω[X]} {U : Ω → V} {y : V} (hUp : U ∈ polyFun Ω V)
    (hd : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, g (d.eval x) = d.eval (g x))
    (hU : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, ρ g (U x) = U (g x))
    (hy : ρ τ y = y) (hsy : d.eval s • y = U s) (hc : c ∈ K) (hdc : d.eval c ≠ 0) :
    ρ τ ((d.eval c)⁻¹ • U c) = (d.eval c)⁻¹ • U c := by
  -- Clearing denominators, the claim at `c` reads `Φ c = 0`. By `d(s) • y = U(s)`, `Φ s = 0`.
  let Φ : Ω → V := fun x ↦ (τ • d).eval x • U x - d.eval x • ρ τ (U (τ⁻¹ x))
  have hδ (x : Ω) : (τ • d).eval x = τ (d.eval (τ⁻¹ x)) := by
    simp [smul_eval, AlgEquiv.smul_def]
  have hΦ : Φ ∈ polyFun Ω V :=
    sub_mem (polyFun_smul _ hUp) (polyFun_smul _ (polyFun_twist hsemi τ hUp))
  have hinv (z : Ω) (hz : τ z = z) : τ⁻¹ z = z := by
    simpa using (congrArg (τ⁻¹ : Gal(Ω/E)) hz).symm
  have hΦs : Φ s = 0 := by
    simp only [Φ, hδ, hinv s hτs, ← hsy, hsemi, hy]
    rw [smul_comm, sub_self]
  have hΦg (g) (hg : g ∈ (adj (adj K t) r).fixingSubgroup) (x : Ω) : ρ g (Φ x) = Φ (g x) := by
    obtain ⟨hg', hgr⟩ := mem_fixingSubgroup_adj.1 hg
    have hconj := conj_mem_fixingSubgroup_adj hτ hτt (mem_fixingSubgroup_adj.1 hg').1 hgr
    have h1 : g * τ = τ * (τ⁻¹ * g * τ) := by group
    have h2 (z : Ω) : (τ⁻¹ * g * τ) (τ⁻¹ z) = τ⁻¹ (g z) := by simp
    have h3 (z : Ω) : g (τ z) = τ ((τ⁻¹ * g * τ) z) := by simp
    have h4 (v : V) : ρ g (ρ τ v) = ρ τ (ρ (τ⁻¹ * g * τ) v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, h1]
    simp only [Φ, map_sub, hsemi, hδ, hU g hg', hd g hg']
    rw [h3, h4, hd _ hconj, hU _ hconj, h2]
  -- As `Φ` is equivariant over `K(t, τ t)`, it vanishes at every conjugate `s + n` of `s`.
  have hΦc : Φ c = 0 := by
    refine (Submodule.mem_bot Ω).1 <| polyFun_mem hΦ ⊥ (S := Set.range fun n : ℕ ↦ s + n)
      (Set.infinite_range_of_injective fun m n h ↦ ?_) ?_ c
    · have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
      simpa using h
    · rintro _ ⟨n, rfl⟩
      obtain ⟨g, hg, hgs⟩ := exists_mem_fixingSubgroup_apply_eq (t := s + n) hs fun h ↦
        hs (by simpa using h.sub (isAlgebraic_algebraMap (n : adj (adj K t) r)))
      simp [← hgs, ← hΦg g hg, hΦs]
  have hτc : τ c = c := hτ ⟨c, hc⟩
  have hτd : τ (d.eval c) ≠ 0 := by simpa using hdc
  simp only [Φ, hδ, hinv c hτc] at hΦc
  rw [sub_eq_zero] at hΦc
  rw [hsemi, map_inv₀, inv_smul_eq_iff₀ hτd, smul_comm, hΦc,
    inv_smul_smul₀ hdc]

/-- Let `d` and `U` be a polynomial and a polynomial function with coefficients fixed over `K(t)`,
and `y` a vector fixed over `K(s)` with `d(s) • y = U(s)`, where `t` and `s` are independent over
`K`. Then `d(c)⁻¹ • U(c)` is fixed over `K` for `c ∈ K`. -/
private theorem specialize_mem_fixedBy [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} (hK : K.FG) {s t c : Ω} (ht : Transcendental K t)
    (hs : Transcendental (adj K t) s)
    {d : Ω[X]} {U : Ω → V} {y : V} (hUp : U ∈ polyFun Ω V)
    (hd : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, g (d.eval x) = d.eval (g x))
    (hU : ∀ g ∈ (adj K t).fixingSubgroup, ∀ x, ρ g (U x) = U (g x))
    (hy : y ∈ fixedBy ρ (adj K s)) (hsy : d.eval s • y = U s) (hc : c ∈ K)
    (hdc : d.eval c ≠ 0) :
    (d.eval c)⁻¹ • U c ∈ fixedBy ρ K := by
  set e := (d.eval c)⁻¹ • U c
  have he : e ∈ fixedBy ρ (adj K t) := mem_fixedBy.2 fun g hg ↦ by
    have hgc : g c = c := (mem_fixingSubgroup_adj.1 hg).1 ⟨c, hc⟩
    simp only [e, hsemi, map_inv₀, hd g hg, hU g hg, hgc]
  refine mem_fixedBy.2 fun τ hτ ↦ ?_
  obtain ⟨r, hr⟩ := exists_transcendental_of_trdeg_lt
    ((fg_adj (fg_adj (fg_adj hK t) s) (τ t)).trdeg_lt_aleph0.trans_le hΩ)
  have hrts : Transcendental (adj (adj K t) s) r := transc_mono (le_adj _ _) hr
  have hrt : Transcendental (adj K t) r := transc_mono (le_adj _ _) hrts
  have hrs : Transcendental (adj K s) r :=
    transc_mono (adj_le ((le_adj _ _).trans (le_adj _ _)) (mem_adj _ _)) hrts
  have hrτ : Transcendental (adj K (τ t)) r := transc_mono
    (adj_le ((le_adj _ _).trans ((le_adj _ _).trans (le_adj _ _))) (mem_adj _ _)) hr
  have hτt : Transcendental K (τ t) := by
    let φ : Gal(Ω/K) := K.fixingSubgroupEquiv ⟨τ, hτ⟩
    exact fun h ↦ ht ((isAlgebraic_algHom_iff φ.toAlgHom φ.injective).1 h)
  -- move `t` to `r`, fixing `s`
  obtain ⟨τ₁, hτ₁, hτ₁t⟩ := exists_mem_fixingSubgroup_apply_eq (transc_comm ht hs) hrs
  -- move `t` to `τ t`, fixing `r`
  obtain ⟨τ₂, hτ₂, hτ₂t⟩ := exists_mem_fixingSubgroup_apply_eq (transc_comm ht hrt)
    (transc_comm hτt hrτ)
  have hτ₁' := mem_fixingSubgroup_adj.1 hτ₁
  have hτ₂' := mem_fixingSubgroup_adj.1 hτ₂
  have h₁ : ρ τ₁ e = e := apply_eq_of_moves hsemi hτ₁'.1 hτ₁'.2 hτ₁t
    (transc_comm hs hrts) hUp hd hU (mem_fixedBy.1 hy _ hτ₁) hsy hc hdc
  have h₂ : ρ (τ₁⁻¹ * τ₂ * τ₁) e = e := mem_fixedBy.1 he _ <|
    conj_mem_fixingSubgroup_adj hτ₁'.1 hτ₁t hτ₂'.1 hτ₂'.2
  have h₃ : ρ (τ₂⁻¹ * τ) e = e := mem_fixedBy.1 he _ <| mem_fixingSubgroup_adj.2
    ⟨mul_mem (inv_mem hτ₂'.1) hτ, by simp [← hτ₂t]⟩
  calc ρ τ e = ρ τ₂ (ρ (τ₂⁻¹ * τ) e) := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    _ = ρ τ₂ (ρ τ₁ e) := by rw [h₃, h₁]
    _ = ρ τ₁ (ρ (τ₁⁻¹ * τ₂ * τ₁) e) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; group
    _ = e := by rw [h₂, h₁]

private theorem apply_aeval {L : IntermediateField E Ω} {g : Gal(Ω/E)}
    (hg : g ∈ L.fixingSubgroup) (p : L[X]) (x : Ω) : g (aeval x p) = aeval (g x) p :=
  (aeval_algHom_apply (L.fixingSubgroupEquiv ⟨g, hg⟩).toAlgHom x p).symm

omit [Module E V] in
/-- If the coordinates of `y` in a basis `b` lie in `M(s)`, then a multiple `q(s) • y` with `q` a
polynomial over `M` has coordinates which are polynomials in `s` over `M`. -/
private theorem exists_aeval_smul_eq_sum {M : IntermediateField E Ω} {s : Ω} {ι : Type*}
    (b : Module.Basis ι Ω V) {y : V} (hy : ∀ i, b.repr y i ∈ adj M s) :
    ∃ (q : M[X]) (P : ι → M[X]), aeval s q ≠ 0 ∧
      aeval s q • y = ∑ i ∈ (b.repr y).support, aeval s (P i) • b i := by
  obtain ⟨q, hq, hqP⟩ := TauCeti.IntermediateField.exists_aeval_mul_mem_of_mem_span_adjoin_simple
    (K := M) (x := s) (S := (aeval s : M[X] →ₐ[M] Ω).range) (zero_mem _)
    (fun _ hx _ hz ↦ add_mem hx hz) (fun p _ hx ↦ mul_mem ⟨p, rfl⟩ hx) (b.repr y).support
    (y := b.repr y) (fun i _ ↦ by
      have h1 := Submodule.smul_mem _ (⟨b.repr y i, hy i⟩ : M⟮s⟯)
        (Submodule.subset_span (R := M⟮s⟯)
          (one_mem (aeval s : M[X] →ₐ[M] Ω).range))
      rwa [IntermediateField.smul_def, smul_eq_mul, mul_one] at h1)
  choose! P hP using hqP
  refine ⟨q, P, hq, ?_⟩
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [smul_smul, ← hP i hi]; rfl

/-- The step from `K(t)` to `K` for `t` transcendental over `K`. -/
private theorem mem_span_of_adj [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} (hK : K.FG) {t : Ω} (ht : Transcendental K t) {w : V}
    (hspan : Submodule.span Ω (fixedBy ρ (adj K t) : Set V) = ⊤)
    (hw : w ∈ fixedBy ρ (adj K t)) :
    w ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  obtain ⟨s, hs⟩ := exists_transcendental_of_trdeg_lt ((fg_adj hK t).trdeg_lt_aleph0.trans_le hΩ)
  obtain ⟨σ, hσ, hσt⟩ := exists_mem_fixingSubgroup_apply_eq ht (transc_mono (le_adj K t) hs)
  let b := Module.Basis.ofSpan hspan.ge
  have hb (i) : b i ∈ fixedBy ρ (adj K t) := Module.Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩
  set y := ρ σ w with hyw
  have hy : y ∈ fixedBy ρ (adj K s) := mem_fixedBy.2 fun g hg ↦ by
    have hg' := mem_fixingSubgroup_adj.1 hg
    have h := mem_fixedBy.1 hw (σ⁻¹ * g * σ) <|
      conj_mem_fixingSubgroup_adj hσ hσt hg'.1 hg'.2
    rw [hyw, ← mul_apply_eq_comp, ← map_mul, show g * σ = σ * (σ⁻¹ * g * σ) by group, map_mul,
      mul_apply_eq_comp, h]
  have hrepr (i) : b.repr y i ∈ adj (adj K t) s :=
    repr_mem hsemi b (fun i ↦ fixedBy_mono (le_adj _ _) (hb i))
      (fixedBy_mono (adj_le ((le_adj _ _).trans (le_adj _ _)) (mem_adj _ _)) hy) i
  obtain ⟨q, P, hq, hsy⟩ := exists_aeval_smul_eq_sum b hrepr
  let U : Ω → V := fun x ↦ ∑ i ∈ (b.repr y).support, aeval x (P i) • b i
  have hUp : U ∈ polyFun Ω V := by
    have : U = ∑ i ∈ (b.repr y).support, fun x ↦ ((P i).map (algebraMap _ Ω)).eval x • b i := by
      ext x; simp [U, eval_map_algebraMap]
    rw [this]
    exact sum_mem fun i _ ↦ eval_smul_mem_polyFun _ _
  have hU (c : Ω) (hc : c ∈ (K : Set Ω) \ {x | IsRoot (q.map (algebraMap _ Ω)) x}) :
      U c ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
    have hdc : (q.map (algebraMap _ Ω)).eval c ≠ 0 := hc.2
    have := specialize_mem_fixedBy hΩ hsemi hK ht hs hUp (d := q.map (algebraMap _ Ω))
      (fun g hg x ↦ by simp only [eval_map_algebraMap, apply_aeval hg])
      (fun g hg x ↦ by simp only [U, map_sum, hsemi, apply_aeval hg, mem_fixedBy.1 (hb _) g hg])
      hy (by rwa [eval_map_algebraMap]) hc.1 hdc
    rw [← smul_inv_smul₀ hdc (U c)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span this)
  have hinf : ((K : Set Ω) \ {x | IsRoot (q.map (algebraMap _ Ω)) x}).Infinite := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
    refine Set.Infinite.sdiff ((Set.infinite_range_of_injective (Nat.cast_injective (R := Ω))).mono
      (Set.range_subset_iff.2 fun n ↦ _root_.natCast_mem K n)) (finite_setOfPred_isRoot ?_)
    rintro h
    exact hq (by rw [← eval_map_algebraMap, h, eval_zero])
  have hys : y ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
    rw [← inv_smul_smul₀ hq y, hsy]
    exact Submodule.smul_mem _ _ (polyFun_mem hUp _ hinf hU s)
  simpa [hyw, ← mul_apply_eq_comp, ← map_mul] using apply_mem_span_fixedBy hsemi (inv_mem hσ) hys

/-- The step from `K(x)` to `K` for `x` algebraic over `K`. -/
private theorem mem_span_of_adj_algebraic
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {K : IntermediateField E Ω} {x : Ω} (hx : IsAlgebraic K x) {w : V}
    (hw : w ∈ fixedBy ρ (adj K x)) :
    w ∈ Submodule.span Ω (fixedBy ρ K : Set V) := by
  have hint : IsIntegral (fixedField K.fixingSubgroup) x := by
    let i := IntermediateField.inclusion
      ((le_fixedField_iff_le_fixingSubgroup (K := K) (H := K.fixingSubgroup)).2 le_rfl)
    refine ⟨(minpoly K x).map i.toRingHom, (minpoly.monic hx.isIntegral).map _, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval K x
  have horb := finite_orbit_of_isIntegral_fixedField hint
  have hcomap : (adj K x).fixingSubgroup.comap K.fixingSubgroup.subtype =
      MulAction.stabilizer K.fixingSubgroup x := by
    ext g
    rw [Subgroup.mem_comap, mem_fixingSubgroup_adj, MulAction.mem_stabilizer_iff,
      Subgroup.smul_def, AlgEquiv.smul_def]
    exact and_iff_right g.property
  have : ((adj K x).fixingSubgroup.comap K.fixingSubgroup.subtype).FiniteIndex := ⟨by
    rw [hcomap, MulAction.index_stabilizer]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self x) horb⟩
  refine mem_span_invariants_of_finiteIndex (F := Ω) (τ := ρ.comp K.fixingSubgroup.subtype)
    K.fixingSubgroup.subtype (adj K x).fixingSubgroup (fun g hg ↦ ?_)
    (fun g a v ↦ by simpa [AlgEquiv.smul_def] using hsemi g a v) fun g hg ↦ mem_fixedBy.1 hw g hg
  exact (_root_.mem_fixingSubgroup_iff _).2 fun a ha ↦ (_root_.mem_fixingSubgroup_iff _).1 hg a
    fun h ↦ h.property ⟨a, ha⟩

/-- **Semilinear descent from a finitely generated extension.** Let `E` be a field of characteristic
zero, `Ω` an algebraically closed extension of `E` of infinite transcendence degree and `ρ` a
semilinear representation of `Gal(Ω/E)` on an `Ω`-vector space `V`. If, for some finitely generated
extension `L` of `E` in `Ω`, the vectors fixed by the automorphisms over `L` span `V`, then so do
the vectors fixed by all of `Gal(Ω/E)`. -/
theorem span_invariants_eq_top_of_fg [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω
      (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤) :
    Submodule.span Ω (ρ.invariants : Set V) = ⊤ := by
  suffices L.FG ∧ (Submodule.span Ω (fixedBy ρ L : Set V) = ⊤ →
      Submodule.span Ω (ρ.invariants : Set V) = ⊤) from this.right hspan
  refine induction_on_adjoin_fg (motive := fun L ↦ L.FG ∧ (Submodule.span Ω (fixedBy ρ L : Set V)
    = ⊤ → Submodule.span Ω (ρ.invariants : Set V) = ⊤)) ⟨fg_bot, fun h ↦ ?_⟩
    (fun K x ⟨hK, h⟩ ↦ ⟨fg_adj hK x, fun hx ↦ h ?_⟩) L hL
  · rw [← h]
    congr 2
    ext v
    simp [mem_fixedBy, Representation.mem_invariants]
  · rw [eq_top_iff]
    refine hx.ge.trans (Submodule.span_le.2 fun w hw ↦ ?_)
    by_cases hxK : IsAlgebraic K x
    · exact mem_span_of_adj_algebraic hsemi hxK hw
    · exact mem_span_of_adj hΩ hsemi hK hxK hx hw

/-- A semilinear representation of `Gal(Ω/E)` is spanned by its invariant vectors if and only if it
is spanned by the vectors fixed by the automorphisms over some finitely generated extension of
`E`. -/
theorem span_invariants_eq_top_iff_exists_fg [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v) :
    Submodule.span Ω (ρ.invariants : Set V) = ⊤ ↔ ∃ L : IntermediateField E Ω, L.FG ∧
      Submodule.span Ω
        (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤ := by
  refine ⟨fun h ↦ ⟨⊥, fg_bot, ?_⟩, fun ⟨L, hL, h⟩ ↦ span_invariants_eq_top_of_fg hΩ hsemi hL h⟩
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun v hv g ↦ (ρ.mem_invariants v).1 hv g

/-- **Effectivity of a semilinear system split over a finitely generated extension.** Under the
assumptions of `span_invariants_eq_top_of_fg`, the canonical map `Ω ⊗[E] ρ.invariants → V` is
bijective: the invariant vectors are an `E`-form of `V`. -/
theorem liftBaseChange_invariants_bijective_of_fg [IsAlgClosed Ω] [CharZero E]
    [IsScalarTower E Ω V] (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω)
    (hsemi : ∀ (g : Gal(Ω/E)) (a : Ω) (v : V), ρ g (a • v) = g a • ρ g v)
    {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω
      (Representation.invariants (ρ.comp L.fixingSubgroup.subtype) : Set V) = ⊤) :
    Function.Bijective (ρ.invariants.subtype.liftBaseChange Ω) :=
  liftBaseChange_invariants_bijective_of_span_eq_top hsemi
    (span_invariants_eq_top_of_fg hΩ hsemi hL hspan)

/-- **Effectivity for algebras.** Let `E` be a field of characteristic zero and `Ω` an algebraically
closed extension of `E` of infinite transcendence degree. Let `act` be an action of `Gal(Ω/E)` on an
`Ω`-algebra `A`, not necessarily commutative, by `E`-algebra automorphisms that is semilinear over
`Ω`, and let `S` be its fixed `E`-subalgebra. If the elements fixed by the automorphisms over some
finitely generated extension `L` of `E` span `A`, then `A` is the base change of `S`. -/
theorem _root_.MonoidHom.isBaseChange_fixedSubalgebra_of_fg {A : Type*} [Ring A] [Algebra E A]
    [Algebra Ω A] [IsScalarTower E Ω A] [IsAlgClosed Ω] [CharZero E]
    (hΩ : ℵ₀ ≤ Algebra.trdeg E Ω) (act : Gal(Ω/E) →* (A ≃ₐ[E] A))
    (hact : ∀ g (a : Ω) x, act g (a • x) = g a • act g x) {L : IntermediateField E Ω} (hL : L.FG)
    (hspan : Submodule.span Ω {x : A | ∀ g ∈ L.fixingSubgroup, act g x = x} = ⊤)
    (S : Subalgebra E A) (hS : ∀ x, x ∈ S ↔ ∀ g, act g x = x) :
    IsBaseChange Ω S.val.toLinearMap := by
  refine IsBaseChange.iff_liftEquiv_bijective.mpr
    ⟨act.liftEquiv_fixedSubalgebra_injective hact S fun x hx ↦ (hS x).mp hx, ?_⟩
  have hinv := span_invariants_eq_top_of_fg (ρ := act.toRepresentation) hΩ
    (fun g a x ↦ by simpa using hact g a x) hL (by
      rw [← hspan]
      congr 1
      ext x
      simp [Representation.mem_invariants])
  refine (LinearMap.range_eq_top (f := (AlgHom.liftEquiv E Ω S A S.val).toLinearMap)).mp ?_
  rw [AlgHom.liftEquiv_toLinearMap, LinearMap.range_liftBaseChange, eq_top_iff, ← hinv]
  exact Submodule.span_mono fun x hx ↦ ⟨⟨x, (hS x).mpr (by simpa using hx)⟩, rfl⟩

end Descent

end TauCeti.GaloisDescent
