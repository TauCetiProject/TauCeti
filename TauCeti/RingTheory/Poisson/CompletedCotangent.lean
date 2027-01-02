/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Value
public import TauCeti.RingTheory.Poisson.Cotangent
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# The Lie–Rinehart algebra of continuous differentials

Let `A` be the coordinate algebra of the `ι`-tuples of Laurent series, a completed polynomial
algebra in the coordinates `q_(i,j)`, and let `ρ` be a jointly continuous Poisson bracket on `A`.
The Kähler differentials of `A` form a Lie–Rinehart algebra (`TauCeti.PoissonBracket.Cotangent`),
but they contain only finite sums `∑ f dg`. This file extends the structure to the module `Ω_cont`
of continuous differentials, the convergent sums `ξ = ∑ f_(i,j) dq_(i,j)`
(`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential`). The anchor is the Hamiltonian map

`ρ♯ξ = ∑ f_(i,j) {q_(i,j), ·}`,

and the bracket is the one which satisfies `[df, dg] = d{f, g}` and the Leibniz rule
`[ξ, f η] = f [ξ, η] + (ρ♯ξ)(f) η`. Bracket and anchor are jointly continuous.

**The construction.** On the free module of the `dq_p`, `p = (i,j)`, the bracket is

`[∑ f_p dq_p, ∑ g_p dq_p] = ∑ (ρ♯ξ)(g_p) dq_p - ∑ (ρ♯η)(f_p) dq_p + ∑ f_p g_q d{q_p, q_q}`

for `ξ = ∑ f_p dq_p` and `η = ∑ g_p dq_p`. There is no condition on the coefficients `f_p` when the
pole order of `p` grows, so the convergence of the last double sum and of `ρ♯ξ` rests on the joint
continuity of `ρ`: the brackets `{q_p, q_q}` are small when both pole orders are large. The Jacobi
identity and the compatibility of the bracket with the anchor hold for the algebraic differentials,
which are dense, and extend by continuity.

## Main definitions

* `TauCeti.PoissonBracket.completedSharp`: the Hamiltonian map on continuous differentials.
* `TauCeti.PoissonBracket.hamiltonianOperator`: the operator `P_q` from cotangent vectors to tangent
  vectors at a finite tuple `q` of Laurent series.
* `TauCeti.PoissonBracket.completedKoszulBracket`: the bracket, as a `k`-bilinear map.
* `TauCeti.PoissonBracket.CompletedCotangent`: the module of continuous differentials with the
  resulting structure of a Lie–Rinehart algebra. The identification with the module is
  `TauCeti.PoissonBracket.ofCompletedDifferential`, and the differential is
  `TauCeti.PoissonBracket.completedD`.
* `TauCeti.PoissonBracket.Cotangent.toCompleted`: the morphism from the algebraic to the continuous
  differentials.

## Main results

* `TauCeti.PoissonBracket.completedKoszulBracket_d_d`,
  `TauCeti.PoissonBracket.completedKoszulBracket_smul_right`: the bracket of exact differentials and
  the Leibniz rule.
* `TauCeti.PoissonBracket.coeff_valueAt_completedKoszulBracket`: a criterion for the value of the
  bracket at a tuple of Laurent series.
* `TauCeti.PoissonBracket.eval_completedSharp_eq_sum_residueProductPairing`: the value of `ρ♯ξ` at
  a tuple of Laurent series, as a residue.
* `TauCeti.PoissonBracket.derivationValue_completedSharp`: the value of `ρ♯ξ` at `q` is `P_q(ξ(q))`.
* `TauCeti.PoissonBracket.eval_apply_eq_sum_residueProductPairing`: the bracket in terms of `P_q`,
  `{f, g}(q) = ∑ i, Res(∇g(q)_i P_q(∇f(q))_i dX)`.
* `TauCeti.PoissonBracket.sum_residueProductPairing_hamiltonianOperator_eq_neg_swap`: the operator
  `P_q` is skew for the residue pairing.
* `TauCeti.PoissonBracket.completedSharp_completedKoszulBracket`,
  `TauCeti.PoissonBracket.completedKoszulBracket_leibniz_lie`: the anchor preserves brackets, and
  the Jacobi identity.
* `TauCeti.PoissonBracket.continuous_completedSharp_uncurry`,
  `TauCeti.PoissonBracket.continuous_completedKoszulBracket`: the joint continuity of the anchor and
  of the bracket.
* `TauCeti.PoissonBracket.Cotangent.denseRange_toCompleted`: the algebraic differentials are dense.

## References

* J. Huebschmann, *Poisson cohomology and quantization*, J. Reine Angew. Math. 408 (1990), 57–113,
  Theorem 3.8, for the algebraic differentials.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3, for the continuous differentials of the functions on connections and opers on the
  punctured disc.
-/

public section

noncomputable section

open Filter KaehlerDifferential Topology
open scoped LaurentSeries
open TauCeti.LaurentCoordinateAlgebra TauCeti.LaurentCoordinateAlgebra.CompletedDifferential

namespace TauCeti.PoissonBracket

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "Ω" => CompletedDifferential ι k

variable (ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k))
  (hρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
    ρ y.1 y.2)

/-! ### The Hamiltonian map -/

section Sharp

include hρ

/-- The brackets `{q_(i,j), g}` tend to zero as `j → -∞` and `g → f`, uniformly in `i`. -/
private theorem tendsto_coord_apply (f : 𝒜) :
    Tendsto (fun y : (ι × ℤ) × 𝒜 ↦ ρ (coord y.1.1 y.1.2) y.2) (comap Prod.snd atBot ×ˢ 𝓝 f)
      (𝓝 0) :=
  (hρ.tendsto' (0, f) 0 (by simp)).comp
    ((tendsto_coord.comp tendsto_fst).prodMk_nhds tendsto_snd)

private theorem tendsto_coord_apply_const (f : 𝒜) :
    Tendsto (fun p : ι × ℤ ↦ ρ (coord p.1 p.2) f) (comap Prod.snd atBot) (𝓝 0) :=
  (tendsto_coord_apply ρ hρ f).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The value `∑ f_(i,j) {q_(i,j), f}` of the Hamiltonian derivation of `∑ f_(i,j) dq_(i,j)` at
`f`, as a linear map in the differential. -/
private def sharpAt (f : 𝒜) : Ω →ₗ[𝒜] 𝒜 :=
  CompletedDifferential.lift (.id 𝒜) (fun _ ↦ exists_nat_forall_mul_mem_of_mem_nhds_zero) _
    (tendsto_coord_apply_const ρ hρ f)

private theorem sharpAt_d_coord (f : 𝒜) (i : ι) (j : ℤ) :
    sharpAt ρ hρ f (LaurentCoordinateAlgebra.d ι k (coord i j)) = ρ (coord i j) f :=
  lift_d_coord _ _ i j

private theorem continuous_sharpAt (f : 𝒜) : Continuous (sharpAt ρ hρ f) :=
  CompletedDifferential.continuous_lift _ _

private theorem continuous_sharpAt_uncurry :
    Continuous fun y : 𝒜 × Ω ↦ sharpAt ρ hρ y.1 y.2 :=
  continuous_lift_uncurry _ (tendsto_coord_apply_const ρ hρ) (tendsto_coord_apply ρ hρ)
    fun _ ↦ hρ.comp (.prodMk_right _)

/-- **The Hamiltonian map on continuous differentials**: the linear map which sends
`∑ f_(i,j) dq_(i,j)` to the derivation `∑ f_(i,j) {q_(i,j), ·}` of the coordinate algebra. -/
def completedSharp : Ω →ₗ[𝒜] Derivation k 𝒜 𝒜 where
  toFun ξ := .mk'
    { toFun f := sharpAt ρ hρ f ξ
      map_add' f g := by
        rw [← LinearMap.add_apply]
        refine LinearMap.congr_fun (CompletedDifferential.linearMap_ext_of_continuous
          (continuous_sharpAt ρ hρ _)
          ((continuous_sharpAt ρ hρ f).add (continuous_sharpAt ρ hρ g)) fun i j ↦ ?_) ξ
        simp [sharpAt_d_coord]
      map_smul' r f := by
        rw [RingHom.id_apply, ← LinearMap.smul_apply]
        refine LinearMap.congr_fun (CompletedDifferential.linearMap_ext_of_continuous
          (continuous_sharpAt ρ hρ _) ((continuous_sharpAt ρ hρ f).const_smul r) fun i j ↦ ?_) ξ
        simp [sharpAt_d_coord] }
    fun f g ↦ by
      refine LinearMap.congr_fun (CompletedDifferential.linearMap_ext_of_continuous
        (φ := sharpAt ρ hρ (f * g)) (ψ := f • sharpAt ρ hρ g + g • sharpAt ρ hρ f)
        (continuous_sharpAt ρ hρ _) (((continuous_sharpAt ρ hρ g).const_smul f).add
          ((continuous_sharpAt ρ hρ f).const_smul g)) fun i j ↦ ?_) ξ
      simp [sharpAt_d_coord]
  map_add' ξ η := Derivation.ext fun f ↦ map_add (sharpAt ρ hρ f) ξ η
  map_smul' a ξ := Derivation.ext fun f ↦ map_smul (sharpAt ρ hρ f) a ξ

private theorem completedSharp_apply (ξ : Ω) (f : 𝒜) :
    ρ.completedSharp hρ ξ f = sharpAt ρ hρ f ξ :=
  rfl

/-- The value of the Hamiltonian derivation of `∑ f_(i,j) dq_(i,j)` at `f` is the sum of the series
`∑ f_(i,j) {q_(i,j), f}`. -/
theorem hasSum_completedSharp_apply (ξ : Ω) (f : 𝒜) :
    HasSum (fun p ↦ coeff p ξ * ρ (coord p.1 p.2) f) (ρ.completedSharp hρ ξ f) :=
  hasSum_lift _ (tendsto_coord_apply_const ρ hρ f) ξ

/-- The Hamiltonian derivation `ρ♯ξ` is jointly continuous in `ξ` and in its argument. -/
theorem continuous_completedSharp_uncurry :
    Continuous fun y : Ω × 𝒜 ↦ ρ.completedSharp hρ y.1 y.2 := by
  simp only [completedSharp_apply]
  exact (continuous_sharpAt_uncurry ρ hρ).comp continuous_swap

/-- The Hamiltonian map sends `df` to the Hamiltonian derivation of `f`. -/
@[simp]
theorem completedSharp_d (f : 𝒜) :
    ρ.completedSharp hρ (LaurentCoordinateAlgebra.d ι k f) = ρ f := by
  refine Derivation.ext fun g ↦ ?_
  have h : (sharpAt ρ hρ g).compDer (LaurentCoordinateAlgebra.d ι k) = -ρ g :=
    derivation_ext_of_continuous ((continuous_sharpAt ρ hρ g).comp continuous_d)
      (hρ.comp (.prodMk_right g)).neg fun i j ↦ by
        simp [sharpAt_d_coord, ← ρ.apply_skew (coord i j) g]
  simpa [completedSharp_apply, ρ.apply_skew] using Derivation.congr_fun h f

/-- **The value of the Hamiltonian derivation `ρ♯ξ` as a residue.** Let `q` be a tuple of Laurent
series and `f` a function, and let `u` be a tuple of Laurent series whose coefficients are the
values `{q_(i,j), f}(q)`. Then `(ρ♯ξ)(f)(q) = ∑ i, Res(ξ(q)_i u_i dX)`. -/
theorem eval_completedSharp_eq_sum_residueProductPairing [Fintype ι] {R : Type*} [CommRing R]
    [Algebra k R] {q : ι → R⸨X⸩} (hq : ∃ N, IsPoleBound q N) {f : 𝒜} {u : ι → R⸨X⸩}
    (hu : ∀ i j, eval q hq (ρ (coord i j) f) = (u i).coeff j) (ξ : Ω) :
    eval q hq (ρ.completedSharp hρ ξ f) =
      ∑ i, LaurentSeries.residueProductPairing R (valueAt q hq ξ i) (u i) := by
  rw [completedSharp_apply]
  exact eval_apply_eq_sum_residueProductPairing hq (continuous_sharpAt ρ hρ f)
    (fun i j ↦ by rw [sharpAt_d_coord, hu]) ξ

end Sharp

/-! ### The Hamiltonian operator at a tuple of Laurent series -/

section HamiltonianOperator

variable {R : Type*} [CommRing R] [Algebra k R]

include hρ in
/-- The brackets `{q_(i,j), q_(i',j')}` with `j'` bounded above vanish at `q` for `j` small. -/
private theorem eventually_forall_eval_coord_coord_eq_zero [Finite ι] (q : ι → R⸨X⸩) (i i' : ι)
    (B : ℤ) :
    ∀ᶠ j in atBot, ∀ j' < B,
      eval q (exists_isPoleBound q) (ρ (coord i j) (coord i' j')) = 0 := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hc : Continuous fun y : 𝒜 × 𝒜 ↦ eval q (exists_isPoleBound q) (ρ y.1 y.2) :=
    (continuous_eval _).comp hρ
  have hcoord (i : ι) : Tendsto (fun j : ℤ ↦ coord (k := k) i j) atBot (𝓝 0) :=
    tendsto_coord.comp ((tendsto_comap_iff (f := fun j : ℤ ↦ (i, j))).2 tendsto_id)
  -- if `j` and `j'` are both small this is the joint continuity of the bracket
  have h₁ : ∀ᶠ y : ℤ × ℤ in atBot ×ˢ atBot,
      eval q (exists_isPoleBound q) (ρ (coord i y.1) (coord i' y.2)) = 0 := by
    have := (hc.tendsto' (0, 0) 0 (by simp)).comp
      (((hcoord i).comp tendsto_fst).prodMk_nhds ((hcoord i').comp tendsto_snd))
    simpa [nhds_discrete] using this
  rw [prod_atBot_atBot_eq] at h₁
  obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atBot.1 h₁
  -- only finitely many `j'` remain
  have h₂ : ∀ᶠ j in atBot, ∀ j' ∈ Set.Ico N' B,
      eval q (exists_isPoleBound q) (ρ (coord i j) (coord i' j')) = 0 :=
    (eventually_all_finite (Set.finite_Ico N' B)).2 fun j' _ ↦ by
      have := (hc.tendsto' (0, coord i' j') 0 (by simp)).comp
        ((hcoord i).prodMk_nhds (tendsto_const_nhds (x := coord i' j')))
      simpa [nhds_discrete] using this
  filter_upwards [h₂, eventually_le_atBot N] with j hj hjN j' hj'
  obtain h | h := le_total j' N'
  · exact hN (j, j') ⟨hjN, h⟩
  · exact hj j' ⟨h, hj'⟩

variable [Fintype ι] (q : ι → R⸨X⸩)

-- the Hamiltonian vector field of the coordinate `q_(i,j)` at `q`
local notation "H[" i ", " j "]" =>
  derivationValue q (exists_isPoleBound q) (ρ (coord i j))
    (hρ.comp (Continuous.prodMk_right (coord i j)))

/-- If `B` bounds the poles of `v` and `{q_(i,j), q_(i',j')}(q) = 0` for all `j' < B`, then the
pairing of `v` with the Hamiltonian vector field of `q_(i,j)` at `q` vanishes. -/
private theorem sum_residueProductPairing_eq_zero {v : ι → R⸨X⸩} {B : ℕ} (hv : IsPoleBound v B)
    {i : ι} {j : ℤ} (h : ∀ i', ∀ j' < (B : ℤ),
      eval q (exists_isPoleBound q) (ρ (coord i j) (coord i' j')) = 0) :
    ∑ i', LaurentSeries.residueProductPairing R (v i') (H[i, j] i') = 0 := by
  refine Finset.sum_eq_zero fun i' _ ↦ ?_
  have hH : H[i, j] i' ∈ LaurentSeries.lattice R R (B : ℤ) :=
    LaurentSeries.mem_lattice_iff.2 fun j' hj' ↦ by rw [coeff_derivationValue, h i' j' hj']
  rw [LaurentSeries.residueProductPairing_apply]
  exact LaurentSeries.mem_lattice_iff.1 (LaurentSeries.mul_mem_lattice (k := R)
    (LaurentSeries.mem_lattice_iff.2 (isPoleBound_iff.1 hv i')) hH) _ (by omega)

/-- The pairings of a tuple `v` with the Hamiltonian vector fields of the coordinates `q_(i,j)` at
`q` vanish for `j` small. -/
private theorem exists_forall_sum_residueProductPairing_eq_zero (v : ι → R⸨X⸩) (i : ι) :
    ∃ N : ℤ, ∀ j < N, ∑ i', LaurentSeries.residueProductPairing R (v i') (H[i, j] i') = 0 := by
  obtain ⟨B, hB⟩ := exists_isPoleBound v
  obtain ⟨N, hN⟩ := eventually_atBot.1 (eventually_all.2 fun i' ↦
    eventually_forall_eval_coord_coord_eq_zero ρ hρ q i i' B)
  exact ⟨N, fun j hj ↦ sum_residueProductPairing_eq_zero ρ hρ q hB (hN j hj.le)⟩

/-- **The Hamiltonian operator** of a jointly continuous Poisson bracket at a finite tuple `q` of
Laurent series. It sends a cotangent vector `v` at `q`, a tuple of Laurent series, to the tangent
vector `P_q(v)` with

`coeff_j (P_q(v)_i) = -∑ i', Res(v_i' {q_(i,j), ·}(q)_i' dX)`.

For a continuous differential `ξ` the value of the derivation `ρ♯ξ` at `q` is `P_q(ξ(q))`
(`TauCeti.PoissonBracket.derivationValue_completedSharp`). -/
def hamiltonianOperator : (ι → R⸨X⸩) →ₗ[R] ι → R⸨X⸩ where
  toFun v i := HahnSeries.ofSuppBddBelow
    (fun j ↦ -∑ i', LaurentSeries.residueProductPairing R (v i') (H[i, j] i')) <| by
      obtain ⟨N, hN⟩ := exists_forall_sum_residueProductPairing_eq_zero ρ hρ q v i
      exact ⟨N, fun j hj ↦ not_lt.1 fun h ↦ hj (by simp only [hN j h, neg_zero])⟩
  map_add' v w := by
    ext i j
    simp only [Pi.add_apply, HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_add, map_add,
      LinearMap.add_apply, Finset.sum_add_distrib, neg_add]
  map_smul' r v := by
    ext i j
    simp only [Pi.smul_apply, HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_smul, map_smul,
      LinearMap.smul_apply, ← Finset.smul_sum, smul_neg, RingHom.id_apply]

/-- The coefficients of `P_q(v)` are the residue pairings of `v` with the Hamiltonian vector fields
of the coordinates. -/
theorem coeff_hamiltonianOperator (v : ι → R⸨X⸩) (i : ι) (j : ℤ) :
    (ρ.hamiltonianOperator hρ q v i).coeff j =
      -∑ i', LaurentSeries.residueProductPairing R (v i') (H[i, j] i') := by
  simp [hamiltonianOperator]

/-- The value of the Hamiltonian derivation `ρ♯ξ` at a coordinate. -/
@[simp]
theorem coeff_hamiltonianOperator_valueAt (ξ : Ω) (i : ι) (j : ℤ) :
    (ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) i).coeff j =
      eval q (exists_isPoleBound q) (ρ.completedSharp hρ ξ (coord i j)) := by
  rw [coeff_hamiltonianOperator, eval_completedSharp_eq_sum_residueProductPairing ρ hρ
    (exists_isPoleBound q) (u := -H[i, j]) fun i' j' ↦ by
      rw [Pi.neg_apply, HahnSeries.coeff_neg, coeff_derivationValue, ← map_neg, ρ.apply_skew]]
  simp

/-- **The value of `ρ♯ξ` at `q` is `P_q(ξ(q))`.** In particular it depends only on the value of the
continuous differential `ξ` at `q`. -/
@[simp]
theorem derivationValue_completedSharp (ξ : Ω) :
    derivationValue q (exists_isPoleBound q) (ρ.completedSharp hρ ξ)
        ((continuous_completedSharp_uncurry ρ hρ).comp (.prodMk_right ξ)) =
      ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)) := by
  ext i j
  rw [coeff_derivationValue, coeff_hamiltonianOperator_valueAt]

/-- **The first-order flow of a continuous differential**:
`f(q + ε P_q(ξ(q))) = f(q) + ε (ρ♯ξ f)(q)`. -/
@[simp]
theorem snd_evalFirstOrder_hamiltonianOperator_valueAt (ξ : Ω) (f : 𝒜) :
    (evalFirstOrder q (ρ.hamiltonianOperator hρ q (ξ.valueAt q (exists_isPoleBound q)))
      (exists_isPoleBound q) (exists_isPoleBound _) f).snd =
      eval q (exists_isPoleBound q) (ρ.completedSharp hρ ξ f) := by
  simp only [← derivationValue_completedSharp, evalFirstOrder_derivationValue]
  simp

/-- The Hamiltonian vector field of a function `f` at `q` is `P_q(∇f(q))`. -/
@[simp]
theorem coeff_hamiltonianOperator_gradient [DecidableEq ι] (f : 𝒜) (i : ι) (j : ℤ) :
    (ρ.hamiltonianOperator hρ q (gradient q (exists_isPoleBound q) f) i).coeff j =
      eval q (exists_isPoleBound q) (ρ f (coord i j)) := by
  rw [← valueAt_d, coeff_hamiltonianOperator_valueAt, completedSharp_d]

/-- **The bracket in terms of gradients**: `{f, g}(q) = ∑ i, Res(∇g(q)_i P_q(∇f(q))_i dX)`. -/
theorem eval_apply_eq_sum_residueProductPairing [DecidableEq ι] (f g : 𝒜) :
    eval q (exists_isPoleBound q) (ρ f g) =
      ∑ i, LaurentSeries.residueProductPairing R (gradient q (exists_isPoleBound q) g i)
        (ρ.hamiltonianOperator hρ q (gradient q (exists_isPoleBound q) f) i) := by
  have h := snd_evalFirstOrder_hamiltonianOperator_valueAt ρ hρ q
    (LaurentCoordinateAlgebra.d ι k f) g
  rwa [completedSharp_d, valueAt_d, snd_evalFirstOrder_eq_sum_residueProductPairing, eq_comm] at h

/-- The pairing `∑ i, Res(v_i P_q(w)_i dX)` is a finite double sum over the coefficients of `v` and
`w`, if `K` bounds their poles and the brackets `{q_(i,j), q_(i',j')}(q)` vanish for `j < N` and
`j' < K`. -/
private theorem sum_residueProductPairing_hamiltonianOperator_eq_neg_sum {K : ℕ} {N : ℤ}
    (hN : ∀ j < N, ∀ i i', ∀ j' < (K : ℤ),
      eval q (exists_isPoleBound q) (ρ (coord i j) (coord i' j')) = 0)
    {v w : ι → R⸨X⸩} (hv : IsPoleBound v K) (hw : IsPoleBound w K) :
    ∑ i, LaurentSeries.residueProductPairing R (v i) (ρ.hamiltonianOperator hρ q w i) =
      -∑ x ∈ Finset.univ ×ˢ Finset.Icc (-K : ℤ) (-1 - N),
        ∑ y ∈ Finset.univ ×ˢ Finset.Icc (-K : ℤ) (-1 - N), (v x.1).coeff x.2 * (w y.1).coeff y.2 *
          eval q (exists_isPoleBound q) (ρ (coord x.1 (-1 - x.2)) (coord y.1 (-1 - y.2))) := by
  have horder {u : R⸨X⸩} {M : ℤ} (hu : ∀ j < M, u.coeff j = 0) : (M : WithTop ℤ) ≤ u.orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun j hj ↦ hu j (by exact_mod_cast hj)
  have hP (i : ι) : ∀ j < N, (ρ.hamiltonianOperator hρ q w i).coeff j = 0 := fun j hj ↦ by
    rw [coeff_hamiltonianOperator, neg_eq_zero,
      sum_residueProductPairing_eq_zero ρ hρ q hw (hN j hj i)]
  rw [Finset.sum_product, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LaurentSeries.residueProductPairing_apply, LaurentSeries.coeff_mul_eq_sum
    (horder (isPoleBound_iff.1 hv i)) (horder (hP i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [coeff_hamiltonianOperator, mul_neg, Finset.sum_product]
  congr 2
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [LaurentSeries.residueProductPairing_apply, LaurentSeries.coeff_mul_eq_sum (N := N)
    (horder (isPoleBound_iff.1 hw i')) (horder fun j' hj' ↦ ?_)]
  · simp only [coeff_derivationValue]
  · rw [coeff_derivationValue, ← ρ.apply_skew, map_neg, hN j' hj' i' i _ (by omega), neg_zero]

/-- **The Hamiltonian operator is skew for the residue pairing**:
`∑ i, Res(v_i P_q(w)_i dX) = -∑ i, Res(w_i P_q(v)_i dX)` for all tuples `v` and `w`. -/
theorem sum_residueProductPairing_hamiltonianOperator_eq_neg_swap (v w : ι → R⸨X⸩) :
    ∑ i, LaurentSeries.residueProductPairing R (v i) (ρ.hamiltonianOperator hρ q w i) =
      -∑ i, LaurentSeries.residueProductPairing R (w i) (ρ.hamiltonianOperator hρ q v i) := by
  obtain ⟨A, hA⟩ := exists_isPoleBound v
  obtain ⟨B, hB⟩ := exists_isPoleBound w
  have hv := hA.mono (le_max_left A B)
  have hw := hB.mono (le_max_right A B)
  obtain ⟨N, hN⟩ := eventually_atBot.1 (eventually_all.2 fun i ↦ eventually_all.2 fun i' ↦
    eventually_forall_eval_coord_coord_eq_zero ρ hρ q i i' (max A B : ℕ))
  have hN' := fun j (hj : j < N) ↦ hN j hj.le
  rw [sum_residueProductPairing_hamiltonianOperator_eq_neg_sum ρ hρ q hN' hv hw,
    sum_residueProductPairing_hamiltonianOperator_eq_neg_sum ρ hρ q hN' hw hv, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ρ.apply_skew, map_neg, mul_comm ((v _).coeff _), mul_neg]

/-- The Hamiltonian operator of the bracket `r {·, ·}` is `r P_q`. -/
theorem hamiltonianOperator_smul {r : k}
    (hrρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      (r • ρ) y.1 y.2) :
    (r • ρ).hamiltonianOperator hrρ q = algebraMap k R r • ρ.hamiltonianOperator hρ q := by
  ext v i j
  have hH (i' : ι) : derivationValue q (exists_isPoleBound q) ((r • ρ) (coord i j))
      (hrρ.comp (.prodMk_right (coord i j))) i' = algebraMap k R r • H[i, j] i' := by
    ext j'
    simp [PoissonBracket.smul_apply]
  simp only [coeff_hamiltonianOperator, hH, map_smul, ← Finset.smul_sum, LinearMap.smul_apply,
    Pi.smul_apply, HahnSeries.coeff_smul, smul_neg]

/-- The Hamiltonian operator is natural in the coefficients. -/
@[simp]
theorem hamiltonianOperator_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (v : ι → R⸨X⸩) (i : ι) :
    ρ.hamiltonianOperator hρ (fun i ↦ (q i).map φ) (fun i ↦ (v i).map φ) i =
      (ρ.hamiltonianOperator hρ q v i).map φ := by
  ext j
  have hmul (x y : R⸨X⸩) : (x.map φ * y.map φ).coeff (-1) = φ ((x * y).coeff (-1)) := by
    rw [← HahnSeries.mapAlgHom_apply, ← HahnSeries.mapAlgHom_apply, ← map_mul,
      HahnSeries.coeff_mapAlgHom]
  simp only [coeff_hamiltonianOperator, HahnSeries.map_coeff, map_neg, map_sum,
    LaurentSeries.residueProductPairing_apply, derivationValue_map q (exists_isPoleBound q), hmul]

end HamiltonianOperator

/-! ### The bracket -/

section Bracket

/-- The Hamiltonian derivation `ρ♯ξ` as a continuous linear map. -/
private def sharpCLM (ξ : Ω) : 𝒜 →L[k] 𝒜 :=
  ⟨(ρ.completedSharp hρ ξ).toLinearMap,
    (continuous_completedSharp_uncurry ρ hρ).comp (.prodMk_right ξ)⟩

/-- The action of `ρ♯ξ` on the coefficients of a differential. -/
private def nabla (ξ : Ω) : Ω →ₗ[k] Ω :=
  mapCoeff (sharpCLM ρ hρ ξ)

private theorem coeff_nabla (ξ η : Ω) (p : ι × ℤ) :
    coeff p (nabla ρ hρ ξ η) = ρ.completedSharp hρ ξ (coeff p η) :=
  coeff_mapCoeff _ _ _

private theorem continuous_nabla : Continuous fun y : Ω × Ω ↦ nabla ρ hρ y.1 y.2 :=
  continuous_mapCoeff_uncurry (φ := sharpCLM ρ hρ) (continuous_completedSharp_uncurry ρ hρ)

private theorem nabla_d_coord (ξ : Ω) (i : ι) (j : ℤ) :
    nabla ρ hρ ξ (LaurentCoordinateAlgebra.d ι k (coord i j)) = 0 :=
  mapCoeff_d_coord (Derivation.map_one_eq_zero _) i j

private theorem nabla_smul (ξ η : Ω) (a : 𝒜) :
    nabla ρ hρ ξ (a • η) = a • nabla ρ hρ ξ η + ρ.completedSharp hρ ξ a • η := by
  ext1 p
  simp [coeff_nabla, mul_comm (coeff p η)]

private theorem smul_nabla (ξ η : Ω) (a : 𝒜) : nabla ρ hρ (a • ξ) η = a • nabla ρ hρ ξ η := by
  ext1 p
  simp [coeff_nabla]

private theorem add_nabla (ξ ξ' η : Ω) :
    nabla ρ hρ (ξ + ξ') η = nabla ρ hρ ξ η + nabla ρ hρ ξ' η := by
  ext1 p
  simp [coeff_nabla]

include hρ in
private theorem tendsto_d_apply_coord (f : 𝒜) :
    Tendsto (fun y : (ι × ℤ) × 𝒜 ↦
      LaurentCoordinateAlgebra.d ι k (ρ y.2 (coord y.1.1 y.1.2)))
      (comap Prod.snd atBot ×ˢ 𝓝 f) (𝓝 0) := by
  refine (continuous_d.tendsto' 0 0 (map_zero _)).comp ?_
  refine ((tendsto_coord_apply ρ hρ f).neg.congr fun y ↦ ρ.apply_skew _ _).trans ?_
  rw [neg_zero]

include hρ in
private theorem tendsto_d_apply_coord_const (f : 𝒜) :
    Tendsto (fun p : ι × ℤ ↦ LaurentCoordinateAlgebra.d ι k (ρ f (coord p.1 p.2)))
      (comap Prod.snd atBot) (𝓝 0) :=
  (tendsto_d_apply_coord ρ hρ f).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The linear map `∑ g_(i,j) dq_(i,j) ↦ ∑ g_(i,j) d{f, q_(i,j)}`. -/
private def torsionAt (f : 𝒜) : Ω →ₗ[𝒜] Ω :=
  CompletedDifferential.lift (.id 𝒜) (fun _ ↦ exists_nat_forall_smul_mem_of_mem_nhds_zero) _
    (tendsto_d_apply_coord_const ρ hρ f)

private theorem torsionAt_d_coord (f : 𝒜) (i : ι) (j : ℤ) :
    torsionAt ρ hρ f (LaurentCoordinateAlgebra.d ι k (coord i j)) =
      LaurentCoordinateAlgebra.d ι k (ρ f (coord i j)) :=
  lift_d_coord _ _ i j

private theorem continuous_torsionAt (f : 𝒜) : Continuous (torsionAt ρ hρ f) :=
  CompletedDifferential.continuous_lift _ _

private theorem continuous_torsionAt_uncurry :
    Continuous fun y : 𝒜 × Ω ↦ torsionAt ρ hρ y.1 y.2 :=
  continuous_lift_uncurry _ (tendsto_d_apply_coord_const ρ hρ) (tendsto_d_apply_coord ρ hρ)
    fun _ ↦ continuous_d.comp (hρ.comp (.prodMk_left _))

private theorem torsionAt_zero : torsionAt ρ hρ 0 = 0 :=
  CompletedDifferential.linearMap_ext_of_continuous (continuous_torsionAt ρ hρ 0)
    continuous_const fun i j ↦ by simp [torsionAt_d_coord]

private theorem tendsto_torsionAt_coord (η : Ω) :
    Tendsto (fun y : (ι × ℤ) × Ω ↦ torsionAt ρ hρ (coord y.1.1 y.1.2) y.2)
      (comap Prod.snd atBot ×ˢ 𝓝 η) (𝓝 0) :=
  ((continuous_torsionAt_uncurry ρ hρ).tendsto' (0, η) 0 (by simp [torsionAt_zero])).comp
    ((tendsto_coord.comp tendsto_fst).prodMk_nhds tendsto_snd)

private theorem tendsto_torsionAt_coord_const (η : Ω) :
    Tendsto (fun p : ι × ℤ ↦ torsionAt ρ hρ (coord p.1 p.2) η) (comap Prod.snd atBot) (𝓝 0) :=
  (tendsto_torsionAt_coord ρ hρ η).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The bilinear map with `(dq_p, dq_q) ↦ d{q_p, q_q}`, linear in the first argument. -/
private def torsion (η : Ω) : Ω →ₗ[𝒜] Ω :=
  CompletedDifferential.lift (.id 𝒜) (fun _ ↦ exists_nat_forall_smul_mem_of_mem_nhds_zero) _
    (tendsto_torsionAt_coord_const ρ hρ η)

private theorem torsion_d_coord (η : Ω) (i : ι) (j : ℤ) :
    torsion ρ hρ η (LaurentCoordinateAlgebra.d ι k (coord i j)) =
      torsionAt ρ hρ (coord i j) η :=
  lift_d_coord _ _ i j

private theorem continuous_torsion (η : Ω) : Continuous (torsion ρ hρ η) :=
  CompletedDifferential.continuous_lift _ _

private theorem continuous_torsion_uncurry :
    Continuous fun y : Ω × Ω ↦ torsion ρ hρ y.1 y.2 :=
  continuous_lift_uncurry _ (tendsto_torsionAt_coord_const ρ hρ) (tendsto_torsionAt_coord ρ hρ)
    fun _ ↦ continuous_torsionAt ρ hρ _

private theorem torsion_add (η η' : Ω) :
    torsion ρ hρ (η + η') = torsion ρ hρ η + torsion ρ hρ η' :=
  CompletedDifferential.linearMap_ext_of_continuous (continuous_torsion ρ hρ _)
    ((continuous_torsion ρ hρ η).add (continuous_torsion ρ hρ η')) fun i j ↦ by
      simp [torsion_d_coord]

private theorem torsion_smul (a : 𝒜) (η : Ω) :
    torsion ρ hρ (a • η) = a • torsion ρ hρ η :=
  CompletedDifferential.linearMap_ext_of_continuous (continuous_torsion ρ hρ _)
    ((continuous_torsion ρ hρ η).const_smul a) fun i j ↦ by simp [torsion_d_coord]

private theorem torsion_zero : torsion ρ hρ 0 = 0 := by
  rw [← zero_smul 𝒜 (0 : Ω), torsion_smul, zero_smul]

private theorem torsion_skew (ξ η : Ω) : -torsion ρ hρ ξ η = torsion ρ hρ η ξ := by
  -- by linearity and continuity it suffices to compare the values at `(dq_p, dq_q)`
  induction ξ using CompletedDifferential.inductionOn with
  | isClosed =>
    exact isClosed_eq ((continuous_torsion_uncurry ρ hρ).comp (.prodMk_left η)).neg
      (continuous_torsion ρ hρ η)
  | zero => rw [torsion_zero, LinearMap.zero_apply, map_zero, neg_zero]
  | d_coord i j =>
    rw [torsion_d_coord, ← LinearMap.neg_apply]
    refine LinearMap.congr_fun (CompletedDifferential.linearMap_ext_of_continuous
      (continuous_torsion ρ hρ _).neg (continuous_torsionAt ρ hρ _) fun i' j' ↦ ?_) η
    rw [LinearMap.neg_apply, torsion_d_coord, torsionAt_d_coord, torsionAt_d_coord, ← map_neg,
      ρ.apply_skew]
  | smul f ξ ih => rw [torsion_smul, LinearMap.smul_apply, map_smul, ← ih, smul_neg]
  | add ξ ξ' ih ih' => rw [torsion_add, LinearMap.add_apply, map_add, ← ih, ← ih', neg_add]

/-- **The bracket on continuous differentials** defined by a jointly continuous Poisson bracket on
the coordinate algebra, as a `k`-bilinear map. -/
def completedKoszulBracket : Ω →ₗ[k] Ω →ₗ[k] Ω :=
  .mk₂ k (fun ξ η ↦ nabla ρ hρ ξ η - nabla ρ hρ η ξ + torsion ρ hρ η ξ)
    (fun ξ ξ' η ↦ by simp only [add_nabla, map_add]; abel)
    (fun r ξ η ↦ by
      simp only [← algebraMap_smul 𝒜 r ξ, smul_nabla, map_smul]
      simp only [algebraMap_smul, map_smul, smul_add, smul_sub])
    (fun ξ η η' ↦ by simp only [add_nabla, map_add, torsion_add, LinearMap.add_apply]; abel)
    (fun r ξ η ↦ by
      rw [← algebraMap_smul 𝒜 r η, smul_nabla, torsion_smul]
      simp only [LinearMap.smul_apply, algebraMap_smul, map_smul, smul_add, smul_sub])

local notation "K" => completedKoszulBracket ρ hρ

private theorem completedKoszulBracket_apply (ξ η : Ω) :
    K ξ η = nabla ρ hρ ξ η - nabla ρ hρ η ξ + torsion ρ hρ η ξ :=
  rfl

/-- The bracket on continuous differentials is jointly continuous. -/
theorem continuous_completedKoszulBracket : Continuous fun y : Ω × Ω ↦ K y.1 y.2 :=
  ((continuous_nabla ρ hρ).sub ((continuous_nabla ρ hρ).comp continuous_swap)).add
    ((continuous_torsion_uncurry ρ hρ).comp continuous_swap)

/-- The bracket on continuous differentials is skew-symmetric. -/
theorem completedKoszulBracket_skew (ξ η : Ω) : -K η ξ = K ξ η := by
  rw [completedKoszulBracket_apply, completedKoszulBracket_apply, ← torsion_skew ρ hρ ξ η]
  abel

/-- The Leibniz rule `[ξ, a η] = a [ξ, η] + (ρ♯ξ)(a) η`. -/
@[simp]
theorem completedKoszulBracket_smul_right (ξ : Ω) (a : 𝒜) (η : Ω) :
    K ξ (a • η) = a • K ξ η + ρ.completedSharp hρ ξ a • η := by
  simp only [completedKoszulBracket_apply, nabla_smul, smul_nabla, torsion_smul,
    LinearMap.smul_apply, smul_add, smul_sub]
  abel

/-- The Leibniz rule `[a ξ, η] = a [ξ, η] - (ρ♯η)(a) ξ`. -/
@[simp]
theorem completedKoszulBracket_smul_left (a : 𝒜) (ξ η : Ω) :
    K (a • ξ) η = a • K ξ η - ρ.completedSharp hρ η a • ξ := by
  rw [← completedKoszulBracket_skew, completedKoszulBracket_smul_right,
    ← completedKoszulBracket_skew ρ hρ ξ η, smul_neg]
  abel

/-- If `[dq_(i,j), dg] = d{q_(i,j), g}` for all coordinates, then `[df, dg] = d{f, g}` for
all `f`. -/
private theorem completedKoszulBracket_d_d_of_coord {g : 𝒜}
    (h : ∀ i j, K (LaurentCoordinateAlgebra.d ι k (coord i j)) (LaurentCoordinateAlgebra.d ι k g) =
      LaurentCoordinateAlgebra.d ι k (ρ (coord i j) g)) (f : 𝒜) :
    K (LaurentCoordinateAlgebra.d ι k f) (LaurentCoordinateAlgebra.d ι k g) =
      LaurentCoordinateAlgebra.d ι k (ρ f g) := by
  -- the difference is a continuous derivation in `f`
  let E : Derivation k 𝒜 Ω := .mk'
    { toFun f := K (LaurentCoordinateAlgebra.d ι k f) (LaurentCoordinateAlgebra.d ι k g) -
        LaurentCoordinateAlgebra.d ι k (ρ f g)
      map_add' f f' := by simp only [map_add, LinearMap.add_apply, add_apply]; abel
      map_smul' r f := by simp [smul_sub] } fun f f' ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, map_add, LinearMap.add_apply,
      completedKoszulBracket_smul_left, completedSharp_d, leibniz, add_apply, smul_apply,
      ← ρ.apply_skew g f, ← ρ.apply_skew g f', smul_sub, neg_smul]
    simp only [smul_eq_mul, Derivation.leibniz]
    abel
  have hE_apply (f : 𝒜) : E f = K (LaurentCoordinateAlgebra.d ι k f)
      (LaurentCoordinateAlgebra.d ι k g) - LaurentCoordinateAlgebra.d ι k (ρ f g) := by
    simp only [E, Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  have hE : Continuous E :=
    (((continuous_completedKoszulBracket ρ hρ).comp (continuous_d.prodMk continuous_const)).sub
      (continuous_d.comp (hρ.comp (.prodMk_left g)))).congr fun f ↦ (hE_apply f).symm
  have hE₀ : E = 0 := derivation_ext_of_continuous hE continuous_const fun i j ↦ by
    rw [hE_apply, h, sub_self, _root_.zero_apply]
  rw [← sub_eq_zero, ← hE_apply, hE₀, _root_.zero_apply]

/-- The bracket of exact differentials is `[df, dg] = d{f, g}`. -/
@[simp]
theorem completedKoszulBracket_d_d (f g : 𝒜) :
    K (LaurentCoordinateAlgebra.d ι k f) (LaurentCoordinateAlgebra.d ι k g) =
      LaurentCoordinateAlgebra.d ι k (ρ f g) := by
  have hcoord (i i' : ι) (j j' : ℤ) :
      K (LaurentCoordinateAlgebra.d ι k (coord i j))
          (LaurentCoordinateAlgebra.d ι k (coord i' j')) =
        LaurentCoordinateAlgebra.d ι k (ρ (coord i j) (coord i' j')) := by
    rw [completedKoszulBracket_apply, nabla_d_coord, nabla_d_coord, torsion_d_coord,
      torsionAt_d_coord, sub_zero, zero_add]
  refine completedKoszulBracket_d_d_of_coord ρ hρ (fun i j ↦ ?_) f
  rw [← completedKoszulBracket_skew,
    completedKoszulBracket_d_d_of_coord ρ hρ (fun i' j' ↦ hcoord i' i j' j), ← map_neg,
    ρ.apply_skew]

section Value

variable {R : Type*} [CommRing R] [Algebra k R] {q : ι → R⸨X⸩} (hq : ∃ N, IsPoleBound q N)

/-- **A criterion for the value of the bracket at a tuple of Laurent series.** Let `r` and `s` be
the values at `q` of the Hamiltonian vector fields of `ξ` and `η`. The value of `[ξ, η]` at `q` is
the sum of `∂_r η(q) - ∂_s ξ(q)` and of a term which is linear over the functions in both arguments.
Suppose that `φ ξ η` is a residue pairing with the value of `ξ` for fixed `η`, and with the value of
`η` for fixed `ξ`. If `φ` gives the coefficient of `X ^ n` in the component `i` of the values of the
brackets of the differentials of the coordinates, then `φ` gives this coefficient of the term which
is linear in both arguments. -/
theorem coeff_valueAt_completedKoszulBracket [Fintype ι] {i : ι} {n : ℤ} {φ : Ω → Ω → R}
    (hφl : ∀ η, ∃ u : ι → R⸨X⸩, ∀ ξ,
      φ ξ η = ∑ l, LaurentSeries.residueProductPairing R (valueAt q hq ξ l) (u l))
    (hφr : ∀ ξ, ∃ u : ι → R⸨X⸩, ∀ η,
      φ ξ η = ∑ l, LaurentSeries.residueProductPairing R (valueAt q hq η l) (u l))
    (hφ : ∀ l m l' m', φ (LaurentCoordinateAlgebra.d ι k (coord l m))
        (LaurentCoordinateAlgebra.d ι k (coord l' m')) =
      (valueAt q hq (LaurentCoordinateAlgebra.d ι k (ρ (coord l m) (coord l' m'))) i).coeff n)
    {ξ η : Ω} {r s : ι → R⸨X⸩} (hr : ∃ N, IsPoleBound r N) (hs : ∃ N, IsPoleBound s N)
    (hξ : ∀ f, (evalFirstOrder q r hq hr f).snd = eval q hq (ρ.completedSharp hρ ξ f))
    (hη : ∀ f, (evalFirstOrder q s hq hs f).snd = eval q hq (ρ.completedSharp hρ η f)) :
    (valueAt q hq (K ξ η) i).coeff n = φ ξ η + (valueDeriv q hq r hr η i).coeff n -
      (valueDeriv q hq s hs ξ i).coeff n := by
  -- the term which is linear in both arguments is the value of the torsion
  have hT : eval q hq (coeff (i, -1 - n) (torsion ρ hρ η ξ)) = φ ξ η := by
    have hc {ψ : Ω →ₗ[𝒜] Ω} (hψ : Continuous ψ) : Continuous (coeff (i, -1 - n) ∘ₗ ψ) := by
      rw [LinearMap.coe_comp]
      exact (continuous_coeff _).comp hψ
    obtain ⟨u, hu⟩ := hφl η
    rw [hu, ← LinearMap.comp_apply]
    refine CompletedDifferential.eval_apply_eq_sum_residueProductPairing hq
      (hc (continuous_torsion ρ hρ η)) (fun l m ↦ ?_) ξ
    obtain ⟨v, hv⟩ := hφr (LaurentCoordinateAlgebra.d ι k (coord l m))
    rw [LinearMap.comp_apply, torsion_d_coord,
      ← sum_residueProductPairing_valueAt_d_coord (k := k) hq u, ← hu, hv, ← LinearMap.comp_apply]
    refine CompletedDifferential.eval_apply_eq_sum_residueProductPairing hq
      (hc (continuous_torsionAt ρ hρ _)) (fun l' m' ↦ ?_) η
    rw [LinearMap.comp_apply, torsionAt_d_coord, ← coeff_valueAt, ← hφ, hv,
      sum_residueProductPairing_valueAt_d_coord]
  rw [coeff_valueAt, completedKoszulBracket_apply]
  simp only [map_add, map_sub, coeff_nabla, hT, coeff_valueDeriv, hξ, hη]
  ring

end Value

/-! ### Comparison with the algebraic differentials -/

local notation "j" => CompletedDifferential.ofKaehler ι k

/-- The Hamiltonian map on continuous differentials extends the one on algebraic differentials. -/
@[simp]
theorem completedSharp_ofKaehler (α : Ω[𝒜⁄k]) :
    ρ.completedSharp hρ (j α) = ρ.sharp α := by
  have h : ρ.completedSharp hρ ∘ₗ j = ρ.sharp :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun f ↦ by simp)
  exact LinearMap.congr_fun h α

/-- The bracket on continuous differentials extends the Koszul bracket on algebraic
differentials. -/
@[simp]
theorem completedKoszulBracket_ofKaehler (α β : Ω[𝒜⁄k]) :
    K (j α) (j β) = j (ρ.koszulBracket α β) := by
  have step (α : Ω[𝒜⁄k]) (h : ∀ g : 𝒜, K (j α) (j (D k 𝒜 g)) =
      j (ρ.koszulBracket α (D k 𝒜 g))) (β : Ω[𝒜⁄k]) :
      K (j α) (j β) = j (ρ.koszulBracket α β) := by
    induction β using KaehlerDifferential.inductionOn with
    | D g => exact h g
    | smul a β ih =>
      have h₁ : j (a • β) = a • j β := map_smul _ a β
      have h₂ : j (a • ρ.koszulBracket α β) = a • j (ρ.koszulBracket α β) :=
        map_smul _ a _
      have h₃ : j (ρ.sharp α a • β) = ρ.sharp α a • j β := map_smul _ _ β
      rw [h₁, completedKoszulBracket_smul_right, ih, completedSharp_ofKaehler,
        koszulBracket_smul_right, map_add, h₂, h₃]
    | add β β' ih ih' => simp only [map_add, ih, ih']
  have hD (f g : 𝒜) : K (j (D k 𝒜 f)) (j (D k 𝒜 g)) = j (ρ.koszulBracket (D k 𝒜 f) (D k 𝒜 g)) := by
    simp only [koszulBracket_D_D, CompletedDifferential.ofKaehler_D, completedKoszulBracket_d_d]
  refine step α (fun g ↦ ?_) β
  rw [← completedKoszulBracket_skew, step (D k 𝒜 g) (hD g) α, ← map_neg, koszulBracket_skew]

/-- The bracket on continuous differentials is alternating. -/
@[simp]
theorem completedKoszulBracket_self (ξ : Ω) : K ξ ξ = 0 := by
  refine denseRange_ofKaehler.induction_on (p := fun ξ ↦ K ξ ξ = 0) ξ
    (isClosed_eq ((continuous_completedKoszulBracket ρ hρ).comp (continuous_id.prodMk
      continuous_id)) continuous_const) fun α ↦ ?_
  rw [completedKoszulBracket_ofKaehler, koszulBracket_self, map_zero]

/-- The Hamiltonian map carries the bracket of continuous differentials to the commutator of
derivations. -/
@[simp]
theorem completedSharp_completedKoszulBracket (ξ η : Ω) :
    ρ.completedSharp hρ (K ξ η) = ⁅ρ.completedSharp hρ ξ, ρ.completedSharp hρ η⁆ := by
  have hS := continuous_completedSharp_uncurry ρ hρ
  have hK := continuous_completedKoszulBracket ρ hρ
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply]
  refine denseRange_ofKaehler.induction_on₂ (p := fun ξ η ↦ ρ.completedSharp hρ (K ξ η) f =
    ρ.completedSharp hρ ξ (ρ.completedSharp hρ η f) -
      ρ.completedSharp hρ η (ρ.completedSharp hρ ξ f)) ?_ (fun α β ↦ ?_) ξ η
  · have h₁ : Continuous fun y : Ω × Ω ↦ ρ.completedSharp hρ y.1 (ρ.completedSharp hρ y.2 f) :=
      hS.comp (continuous_fst.prodMk (hS.comp (continuous_snd.prodMk continuous_const)))
    exact isClosed_eq (hS.comp (hK.prodMk continuous_const)) (h₁.sub (h₁.comp continuous_swap))
  · rw [completedKoszulBracket_ofKaehler]
    simp only [completedSharp_ofKaehler]
    rw [sharp_koszulBracket, Derivation.commutator_apply]

/-- The Jacobi identity for the bracket on continuous differentials, in the form of a Leibniz
rule. -/
theorem completedKoszulBracket_leibniz_lie (ξ η ζ : Ω) :
    K ξ (K η ζ) = K (K ξ η) ζ + K η (K ξ ζ) := by
  have hK := continuous_completedKoszulBracket ρ hρ
  refine denseRange_ofKaehler.induction_on₃
    (p := fun ξ η ζ ↦ K ξ (K η ζ) = K (K ξ η) ζ + K η (K ξ ζ)) ?_ (fun α β γ ↦ ?_) ξ η ζ
  · have h₁ : Continuous fun y : Ω × Ω × Ω ↦ K y.1 (K y.2.1 y.2.2) :=
      hK.comp (continuous_fst.prodMk (hK.comp continuous_snd))
    have h₂ : Continuous fun y : Ω × Ω × Ω ↦ K (K y.1 y.2.1) y.2.2 :=
      hK.comp ((hK.comp (by fun_prop : Continuous fun y : Ω × Ω × Ω ↦ (y.1, y.2.1))).prodMk
        (by fun_prop))
    exact isClosed_eq h₁ (h₂.add (h₁.comp
      (by fun_prop : Continuous fun y : Ω × Ω × Ω ↦ (y.2.1, y.1, y.2.2))))
  · simp only [completedKoszulBracket_ofKaehler, ← map_add, ← koszulBracket_leibniz_lie]

end Bracket

/-! ### The Lie–Rinehart algebra -/

/-- **The Lie–Rinehart algebra of continuous differentials** of the coordinate algebra, for a
jointly continuous Poisson bracket `ρ`: the module of continuous differentials with the bracket such
that `⁅df, dg⁆ = d{f, g}` and with the Hamiltonian map as anchor. It is a type synonym, since the
bracket depends on `ρ`. -/
def CompletedCotangent (_ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k))
    (_hρ : Continuous fun y : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      _ρ y.1 y.2) : Type _ :=
  CompletedDifferential ι k

section CompletedCotangent

local notation "𝒯" => ρ.CompletedCotangent hρ

instance : AddCommGroup 𝒯 := inferInstanceAs (AddCommGroup Ω)

instance : Module 𝒜 𝒯 := inferInstanceAs (Module 𝒜 Ω)

instance : Module k 𝒯 := inferInstanceAs (Module k Ω)

instance : IsScalarTower k 𝒜 𝒯 := inferInstanceAs (IsScalarTower k 𝒜 Ω)

instance : UniformSpace 𝒯 := inferInstanceAs (UniformSpace Ω)

instance : IsUniformAddGroup 𝒯 := inferInstanceAs (IsUniformAddGroup Ω)

instance : ContinuousSMul 𝒜 𝒯 := inferInstanceAs (ContinuousSMul 𝒜 Ω)

instance : IsLinearTopology 𝒜 𝒯 := inferInstanceAs (IsLinearTopology 𝒜 Ω)

instance : T2Space 𝒯 := inferInstanceAs (T2Space Ω)

instance : CompleteSpace 𝒯 := inferInstanceAs (CompleteSpace Ω)

/-- The identification of the module of continuous differentials with the Lie–Rinehart algebra. -/
def ofCompletedDifferential : Ω ≃L[𝒜] 𝒯 := .refl 𝒜 _

/-- The differential of the coordinate algebra with values in the Lie–Rinehart algebra of
continuous differentials. -/
def completedD : Derivation k 𝒜 𝒯 :=
  (ρ.ofCompletedDifferential hρ).toLinearEquiv.toLinearMap.compDer (LaurentCoordinateAlgebra.d ι k)

/-- The identification with the module of continuous differentials carries `df` to `df`. -/
@[simp]
theorem ofCompletedDifferential_d (f : 𝒜) :
    ρ.ofCompletedDifferential hρ (LaurentCoordinateAlgebra.d ι k f) = ρ.completedD hρ f :=
  (rfl)

/-- The inverse of the identification with the module of continuous differentials carries `df` to
`df`. -/
@[simp]
theorem ofCompletedDifferential_symm_completedD (f : 𝒜) :
    (ρ.ofCompletedDifferential hρ).symm (ρ.completedD hρ f) = LaurentCoordinateAlgebra.d ι k f :=
  (rfl)

/-- The differential is continuous. -/
@[fun_prop]
theorem continuous_completedD : Continuous (ρ.completedD hρ) :=
  (ρ.ofCompletedDifferential hρ).continuous.comp continuous_d

instance : LieRing 𝒯 where
  bracket x y := ρ.ofCompletedDifferential hρ (ρ.completedKoszulBracket hρ
    ((ρ.ofCompletedDifferential hρ).symm x) ((ρ.ofCompletedDifferential hρ).symm y))
  add_lie x y z := by rw [map_add, map_add, LinearMap.add_apply, map_add]
  lie_add x y z := by rw [map_add, map_add, map_add]
  lie_self x := by rw [completedKoszulBracket_self, map_zero]
  leibniz_lie x y z := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_add,
      ← completedKoszulBracket_leibniz_lie]

/-- The bracket of the Lie–Rinehart algebra of continuous differentials, read in the module of
continuous differentials. -/
@[simp]
theorem ofCompletedDifferential_symm_lie (x y : 𝒯) :
    (ρ.ofCompletedDifferential hρ).symm ⁅x, y⁆ = ρ.completedKoszulBracket hρ
      ((ρ.ofCompletedDifferential hρ).symm x) ((ρ.ofCompletedDifferential hρ).symm y) :=
  (rfl)

/-- The bracket of the Lie–Rinehart algebra of continuous differentials on elements given by
continuous differentials. -/
@[simp]
theorem ofCompletedDifferential_lie_ofCompletedDifferential (ξ η : Ω) :
    ⁅ρ.ofCompletedDifferential hρ ξ, ρ.ofCompletedDifferential hρ η⁆ =
      ρ.ofCompletedDifferential hρ (ρ.completedKoszulBracket hρ ξ η) :=
  (rfl)

/-- The bracket of exact differentials is `⁅df, dg⁆ = d{f, g}`. -/
@[simp]
theorem completedD_lie_completedD (f g : 𝒜) :
    ⁅ρ.completedD hρ f, ρ.completedD hρ g⁆ = ρ.completedD hρ (ρ f g) := by
  simp only [← ofCompletedDifferential_d, ofCompletedDifferential_lie_ofCompletedDifferential,
    completedKoszulBracket_d_d]

/-- The bracket is jointly continuous. -/
theorem continuous_lie_completedCotangent : Continuous fun y : 𝒯 × 𝒯 ↦ ⁅y.1, y.2⁆ :=
  ((ρ.ofCompletedDifferential hρ).continuous.comp ((continuous_completedKoszulBracket ρ hρ).comp
    ((ρ.ofCompletedDifferential hρ).symm.continuous.prodMap
      (ρ.ofCompletedDifferential hρ).symm.continuous))).congr fun y ↦
        (ρ.ofCompletedDifferential hρ).symm.injective <| by simp

/-- The Lie–Rinehart algebra of continuous differentials acts on the coordinate algebra through the
Hamiltonian map. -/
instance : LieRingModule 𝒯 𝒜 where
  bracket x f := ρ.completedSharp hρ ((ρ.ofCompletedDifferential hρ).symm x) f
  add_lie x y f := by simp
  lie_add x f g := by simp
  leibniz_lie x y f := by
    rw [ofCompletedDifferential_symm_lie, completedSharp_completedKoszulBracket,
      Derivation.commutator_apply, sub_add_cancel]

/-- A continuous differential `ξ` acts on the coordinate algebra by the derivation `ρ♯ξ`. -/
@[simp]
theorem ofCompletedDifferential_lie (ξ : Ω) (f : 𝒜) :
    ⁅ρ.ofCompletedDifferential hρ ξ, f⁆ = ρ.completedSharp hρ ξ f :=
  (rfl)

/-- The action on the coordinate algebra in terms of the Hamiltonian map. -/
theorem completedCotangent_lie_def (x : 𝒯) (f : 𝒜) :
    ⁅x, f⁆ = ρ.completedSharp hρ ((ρ.ofCompletedDifferential hρ).symm x) f :=
  (rfl)

/-- The differential `df` acts on the coordinate algebra by the Hamiltonian derivation
`{f, ·}`. -/
@[simp]
theorem completedD_lie (f g : 𝒜) : ⁅ρ.completedD hρ f, g⁆ = ρ f g := by
  rw [completedCotangent_lie_def, ofCompletedDifferential_symm_completedD, completedSharp_d]

/-- The action on the coordinate algebra is jointly continuous. -/
theorem continuous_lie_coordinateAlgebra : Continuous fun y : 𝒯 × 𝒜 ↦ ⁅y.1, y.2⁆ := by
  simp only [completedCotangent_lie_def]
  exact (continuous_completedSharp_uncurry ρ hρ).comp
    ((ρ.ofCompletedDifferential hρ).symm.continuous.prodMap continuous_id)

instance : LieRinehartRing 𝒜 𝒯 where
  lie_smul_eq_mul' a b x := by simp [completedCotangent_lie_def]
  leibniz_mul_right' x a b := by simp [completedCotangent_lie_def, mul_comm b]
  leibniz_smul_right' x y a := (ρ.ofCompletedDifferential hρ).symm.injective <| by
    simp [completedCotangent_lie_def]

instance : LieAlgebra k 𝒯 where
  lie_smul r x y := by
    rw [← algebraMap_smul 𝒜 r y, LieRinehartRing.leibniz_smul_right, completedCotangent_lie_def,
      Derivation.map_algebraMap, zero_smul, add_zero, algebraMap_smul]

instance : LieRinehartAlgebra k 𝒜 𝒯 where
  smul_lie r x a := by
    rw [← algebraMap_smul 𝒜 r x, LieRinehartRing.lie_smul_eq_mul, Algebra.smul_def]
  lie_smul r x a := by
    rw [completedCotangent_lie_def, completedCotangent_lie_def, Derivation.map_smul]

/-- The anchor of the Lie–Rinehart algebra of continuous differentials is the Hamiltonian map. -/
@[simp]
theorem anchor_ofCompletedDifferential (ξ : Ω) :
    LieRinehartAlgebra.anchor k 𝒜 𝒯 (ρ.ofCompletedDifferential hρ ξ) = ρ.completedSharp hρ ξ :=
  Derivation.ext fun f ↦ by simp

/-- The anchor sends `df` to the Hamiltonian derivation `{f, ·}`. -/
@[simp]
theorem anchor_completedD (f : 𝒜) :
    LieRinehartAlgebra.anchor k 𝒜 𝒯 (ρ.completedD hρ f) = ρ f :=
  Derivation.ext fun g ↦ by simp

/-- **The comparison with the algebraic differentials**: the morphism of Lie–Rinehart algebras
`f dg ↦ f dg` from the cotangent Lie–Rinehart algebra of `ρ` to the one of continuous
differentials. -/
def Cotangent.toCompleted : LieRinehartAlgebra.Hom (.id k 𝒜) ρ.Cotangent 𝒯 :=
  Cotangent.lift (ρ.completedD hρ) (completedD_lie ρ hρ) (completedD_lie_completedD ρ hρ)

/-- The comparison with the algebraic differentials sends `df` to `df`. -/
@[simp]
theorem Cotangent.toCompleted_d (f : 𝒜) :
    Cotangent.toCompleted ρ hρ (ρ.d f) = ρ.completedD hρ f :=
  Cotangent.lift_d _ _ _ f

/-- The comparison with the algebraic differentials is the map
`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.ofKaehler` on the modules of
differentials. -/
@[simp]
theorem Cotangent.toCompleted_ofKaehler (α : Ω[𝒜⁄k]) :
    Cotangent.toCompleted ρ hρ (ρ.ofKaehler α) =
      ρ.ofCompletedDifferential hρ (CompletedDifferential.ofKaehler ι k α) := by
  have hD : (ρ.completedD hρ).liftKaehlerDifferential =
      (ρ.ofCompletedDifferential hρ).toLinearEquiv.toLinearMap ∘ₗ
        CompletedDifferential.ofKaehler ι k :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun f ↦ by simp)
  exact (Cotangent.lift_ofKaehler _ _ _ α).trans (LinearMap.congr_fun hD α)

/-- The algebraic differentials are dense in the continuous ones. -/
theorem Cotangent.denseRange_toCompleted : DenseRange (Cotangent.toCompleted ρ hρ) := by
  have h : ⇑(Cotangent.toCompleted ρ hρ) ∘ ρ.ofKaehler =
      ρ.ofCompletedDifferential hρ ∘ CompletedDifferential.ofKaehler ι k :=
    funext (Cotangent.toCompleted_ofKaehler ρ hρ)
  exact .of_comp (h ▸ (ρ.ofCompletedDifferential hρ).surjective.denseRange.comp
    denseRange_ofKaehler (ρ.ofCompletedDifferential hρ).continuous)

end CompletedCotangent

end TauCeti.PoissonBracket
