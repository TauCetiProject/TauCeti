/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Functoriality

/-!
# The group structure on `H¹` of a symmetric braided crossed module

Let a topological group `G` act on a crossed module `∂ : T → H` of discrete groups, compatibly with
its structure, and let `{-, -} : H → H → T` be a braiding of the crossed module compatible with the
action of `G` (`TauCeti.CrossedModule.Braiding`, `TauCeti.CrossedModule.Braiding.IsEquivariant`).
The **product** of two `1`-cocycles `(p, u)` and `(q, w)` is the `1`-cocycle

`g ↦ p g * q g`,  `(g, k) ↦ p g • {q g, g • p k} * u g k * p (g * k) • w g k`.

In the language of the group-like category of the crossed module, the defect is the composite of
the braiding `q g * g • p k ⟶ g • p k * q g`, which swaps the two middle factors of
`p g * q g * g • p k * g • q k`, with the defects of the two factors; its coherence is a consequence
of the axioms of the braiding. The product is associative, the trivial `1`-cocycle is a two-sided
identity, and every `1`-cocycle `(p, u)` has a left inverse with map `g ↦ (p g)⁻¹`, all on the
nose. A gauge of the first factor is a gauge of the product, and the twist of a `1`-cocycle by `a`
is, up to a gauge, its product with the twist of the trivial `1`-cocycle by `a`. When the braiding
is symmetric the product is commutative up to the gauge by `g ↦ {q g, p g}`.

So for a symmetric braiding compatible with the action of `G` the product descends to a
**commutative group structure on `H¹(G, T → H)`**, whose identity is the base point. Together with
the commutative group `H⁰(G, T → H)` of `TauCeti.CrossedModule.H0.commGroupOfBraiding`, this is the
abelian group structure on the cohomology of a symmetric braided crossed module, such as Borovoi's
group law on the abelian Galois cohomology of a connected reductive group, computed by the crossed
module `G_sc → G`. Examples of symmetric braidings are those of crossed modules with surjective
boundary, such as `G_sc → G_ad` over an algebraically closed field
(`TauCeti.CrossedModule.Braiding.ofSurjective`), and the trivial braiding of a two-term complex of
commutative groups (`TauCeti.CrossedModule.Braiding.trivial`). The map induced on `H¹` by a
compatible pair whose morphism of crossed modules carries one braiding to the other is a
homomorphism.

## Main definitions

* `TauCeti.CrossedModule.OneCocycle.mul`: the product of `1`-cocycles defined by a braiding.
* `TauCeti.CrossedModule.OneCocycle.inv`: the inverse of a `1`-cocycle for this product.
* `TauCeti.CrossedModule.H1.commGroupOfBraiding`: the commutative group structure on
  `H¹(G, T → H)` of a crossed module with a symmetric braiding compatible with the action of `G`.

## Main results

* `TauCeti.CrossedModule.OneCocycle.mul_assoc`, `TauCeti.CrossedModule.OneCocycle.one_mul`,
  `TauCeti.CrossedModule.OneCocycle.mul_one`, `TauCeti.CrossedModule.OneCocycle.inv_mul_cancel`:
  the product of `1`-cocycles is associative, with identity the trivial `1`-cocycle and left
  inverses.
* `TauCeti.CrossedModule.H1.mk_mul_comm`: for a symmetric braiding the products of two
  `1`-cocycles in either order are cohomologous.
* `TauCeti.CrossedModule.H1.mk_mul_eq_mk_mul`, `TauCeti.CrossedModule.H1.mk_inv_eq_mk_inv`: the
  class of a product and of an inverse only depends on the classes of the `1`-cocycles involved.
* `TauCeti.CrossedModule.H1.mk_mul`, `TauCeti.CrossedModule.H1.mk_inv`,
  `TauCeti.CrossedModule.H1.one_eq_mk_one`: the product, inverse and identity of classes in
  `H¹(G, T → H)`.
* `TauCeti.CrossedModule.H1.map_mul`, `TauCeti.CrossedModule.H1.mapHom`: functoriality of the group
  structure.

## Implementation notes

The defect of the product evaluates the braiding on values of the maps `G → H` of the factors, so
continuity of the product uses that `H` is discrete, as in Galois cohomology. That the class of a
product only depends on the classes of its factors is deduced from the gauge and twist formulas for
the first factor, associativity, and commutativity up to a gauge, which is where the symmetry of
the braiding is used. The coherence of the defect of the product of `(p, u)` and of a `1`-cocycle
is shown to be equivalent to the coherence of `u`; applied to the defect that makes the product with
`(p, u)` trivial, this gives the coherence of the inverse.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* B. Noohi, *Group cohomology with coefficients in a crossed module*, J. Inst. Math. Jussieu 10
  (2011).
* R. Brown, N. D. Gilbert, *Algebraic models of 3-types and automorphism structures for crossed
  modules*, Proc. London Math. Soc. (3) 59 (1989), §1.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {T H : Type*} [Group T] [Group H] {M : CrossedModule T H}

namespace Braiding

variable (B : M.Braiding)

/-- The first reduction in the coherence of the product of `1`-cocycles `(p, u)` and `(q, w)`, at
`g, k, l`. The variables stand for `P = p g`, `x = q g`, `a = g • p k`, `y = g • q k`,
`b = (g * k) • p l`, `Pkl = g • p (k * l)`, `P'' = p (g * k * l)`, `U1 = g • u k l`,
`U2 = u g (k * l)`, `W1 = g • w k l` and `W2 = w g (k * l)`, and `hU1` is the boundary of
`g • u k l`. The left side is the left side of the coherence of the product; the right side
isolates `P • U1 * U2`, the left side of the coherence of `u`. -/
private theorem coherence_left_aux (P x a b y Pkl P'' : H) (U1 U2 W1 W2 : T)
    (hU1 : M.boundary U1 * Pkl = a * b) :
    M.act (P * x) (M.act a (B y b) * U1 * M.act Pkl W1) *
        (M.act P (B x Pkl) * U2 * M.act P'' W2) =
      M.act P (M.act (x * a) (B y b) * M.act (x * a * b) W1 * B x a * M.act a (B x b)) *
        (M.act P U1 * U2) * M.act P'' W2 := by
  have e1 : M.act Pkl W1 = U1⁻¹ * M.act (a * b) W1 * U1 := by
    rw [← hU1, act_boundary_mul]; group
  have e2 : B x Pkl = M.act x U1⁻¹ * B x a * M.act a (B x b) * U1 := by
    rw [show Pkl = M.boundary U1⁻¹ * (a * b) by rw [map_inv, ← hU1]; group,
      apply_boundary_mul_right, apply_mul_right]
    group
  rw [e1, e2]
  simp only [map_mul, map_inv, MulAut.mul_apply]
  group

/-- The second reduction in the coherence of the product of `1`-cocycles `(p, u)` and `(q, w)`,
at `g, k, l`. The variables stand for `P = p g`, `x = q g`, `a = g • p k`, `b = (g * k) • p l`,
`c = q (g * k)`, `P' = p (g * k)`, `P'' = p (g * k * l)`, `U3 = u g k`, `U4 = u (g * k) l`,
`W1 = g • w k l`, `W2 = w g (k * l)`, `W3 = w g k` and `W4 = w (g * k) l`; `hU3` and `hU4` are the
boundaries of `u g k` and `u (g * k) l`, and `hW` is the coherence of `w`. The left side is the
right side of the coherence of the product; the right side isolates `U3 * U4`, the right side of
the coherence of `u`. -/
private theorem coherence_right_aux (P x a b c P' P'' : H) (U3 U4 W1 W2 W3 W4 : T)
    (hU3 : M.boundary U3 * P' = P * a) (hU4 : M.boundary U4 * P'' = P' * b)
    (hW : M.act x W1 * W2 = W3 * W4) :
    M.act P (B x a) * U3 * M.act P' W3 * (M.act P' (B c b) * U4 * M.act P'' W4) =
      M.act P (B x a * M.act a (W3 * B c b) * M.act (a * b) (W3⁻¹ * M.act x W1)) *
        (U3 * U4) * M.act P'' W2 := by
  have e3 (t : T) : U3 * M.act P' t = M.act (P * a) t * U3 := by
    rw [← hU3, act_boundary_mul]; group
  have e4 (t : T) : U4 * M.act P'' t = M.act (P' * b) t * U4 := by
    rw [← hU4, act_boundary_mul]; group
  have hW4 : W4 = W3⁻¹ * M.act x W1 * W2 := by rw [mul_assoc, hW]; group
  calc M.act P (B x a) * U3 * M.act P' W3 * (M.act P' (B c b) * U4 * M.act P'' W4)
      = M.act P (B x a) * (U3 * M.act P' (W3 * B c b * M.act b (W3⁻¹ * M.act x W1))) *
          (U4 * M.act P'' W2) := by
        rw [hW4, map_mul (M.act P'') _ W2]
        simp only [← mul_assoc]
        rw [mul_assoc _ U4, e4]
        simp only [map_mul, map_inv, MulAut.mul_apply]
        group
    _ = _ := by
        simp only [← mul_assoc]
        rw [mul_assoc _ U3, e3]
        simp only [map_mul, map_inv, MulAut.mul_apply]
        group

/-- The braiding identity identifying the two reductions in the coherence of the product of
`1`-cocycles: with the variables of `coherence_left_aux` and `coherence_right_aux`
(`x = q g`, `a = g • p k`, `b = (g * k) • p l`, `y = g • q k`, `c = q (g * k)`, `W1 = g • w k l`,
`W3 = w g k`, and `hW3` the boundary of `w g k`), the factors acted on by `P = p g` agree. -/
private theorem coherence_braiding_aux (x a b y c : H) (W1 W3 : T)
    (hW3 : M.boundary W3 * c = x * y) :
    M.act (x * a) (B y b) * M.act (x * a * b) W1 * B x a * M.act a (B x b) =
      B x a * M.act a (W3 * B c b) * M.act (a * b) (W3⁻¹ * M.act x W1) := by
  have h1 : W3 * B c b = B (x * y) b * M.act b W3 := by
    rw [← hW3, apply_boundary_mul_left]
    simp
  have h2 : B x a * M.act a (B x b) = B x (a * b) := (B.apply_mul_right x a b).symm
  have h3 (t : T) : B x a * M.act (a * x) t = M.act (x * a) t * B x a := by
    rw [apply_mul_act]; congr 3; group
  have h4 (t : T) : B x (a * b) * M.act (a * b * x) t = M.act (x * a * b) t * B x (a * b) := by
    rw [apply_mul_act]; congr 3; group
  symm
  calc B x a * M.act a (W3 * B c b) * M.act (a * b) (W3⁻¹ * M.act x W1)
      = B x a * M.act a (B (x * y) b) * M.act (a * b * x) W1 := by
        rw [h1]; simp only [map_mul, map_inv, MulAut.mul_apply]; group
    _ = B x a * M.act (a * x) (B y b) * M.act a (B x b) * M.act (a * b * x) W1 := by
        rw [apply_mul_left]; simp only [map_mul, MulAut.mul_apply]; group
    _ = M.act (x * a) (B y b) * (B x a * M.act a (B x b)) * M.act (a * b * x) W1 := by
        rw [h3]; group
    _ = M.act (x * a) (B y b) * (B x (a * b) * M.act (a * b * x) W1) := by
        rw [h2]; group
    _ = _ := by rw [h4, ← h2]; group

/-- The braiding identity behind the associativity of the product of `1`-cocycles. -/
private theorem mul_assoc_aux (P Q S a b P' Q' : H) (u w y : T)
    (hu : M.boundary u * P' = P * a) :
    M.act (P * Q) (B S (a * b)) * (M.act P (B Q a) * u * M.act P' w) * M.act (P' * Q') y =
      M.act P (B (Q * S) a) * u * M.act P' (M.act Q (B S b) * w * M.act Q' y) := by
  have e (t : T) : u * M.act P' t = M.act (P * a) t * u := by
    rw [← hu, act_boundary_mul]; group
  have h (t : T) : B Q a * M.act (a * Q) t = M.act (Q * a) t * B Q a := by
    rw [apply_mul_act]; congr 3; group
  symm
  calc M.act P (B (Q * S) a) * u * M.act P' (M.act Q (B S b) * w * M.act Q' y)
      = M.act P (M.act Q (B S a) * B Q a) * (u * M.act P' (M.act Q (B S b))) * M.act P' w *
          M.act (P' * Q') y := by
        rw [apply_mul_left]; simp only [map_mul, MulAut.mul_apply]; group
    _ = M.act P (M.act Q (B S a) * (B Q a * M.act (a * Q) (B S b))) * u * M.act P' w *
          M.act (P' * Q') y := by
        rw [e]; simp only [map_mul, MulAut.mul_apply]; group
    _ = _ := by
        rw [h, apply_mul_right]; simp only [map_mul, MulAut.mul_apply]; group

/-- The braiding identity behind the commutativity of the product of `1`-cocycles for a symmetric
braiding. -/
private theorem mul_comm_aux [B.IsSymmetric] (x y a b : H) :
    B y x * M.act (x * y) (B b a) * M.act x (B y a) * B (x * a) (y * b) = M.act y (B x b) := by
  rw [IsSymmetric.apply_swap B x y, IsSymmetric.apply_swap B a b, IsSymmetric.apply_swap B a y,
    apply_mul_left, apply_mul_right, apply_mul_right]
  simp only [map_mul, map_inv, MulAut.mul_apply]
  group

end Braiding

variable {G : Type*} [Group G] [MulDistribMulAction G T] [MulDistribMulAction G H]

namespace OneCocycle

/-- The defect `(g, k) ↦ p g • {q g, g • p k} * u g k * p (g * k) • w g k` of the product of two
`1`-cocycles `(p, u)` and `(q, w)`. -/
private def mulDefect (B : M.Braiding) (p q : G → H) (u w : G → G → T) (g k : G) : T :=
  M.act (p g) (B (q g) (g • p k)) * u g k * M.act (p (g * k)) (w g k)

omit [MulDistribMulAction G T] in
private theorem boundary_mulDefect (B : M.Braiding) {p q : G → H}
    {u w : G → G → T} (hu : ∀ g k, M.boundary (u g k) * p (g * k) = p g * g • p k)
    (hw : ∀ g k, M.boundary (w g k) * q (g * k) = q g * g • q k) (g k : G) :
    M.boundary (mulDefect B p q u w g k) =
      p g * q g * g • (p k * q k) * (p (g * k) * q (g * k))⁻¹ := by
  have hu' : M.boundary (u g k) = p g * g • p k * (p (g * k))⁻¹ := by
    rw [← hu]; group
  have hw' : M.boundary (w g k) = q g * g • q k * (q (g * k))⁻¹ := by
    rw [← hw]; group
  simp only [mulDefect, map_mul, boundary_act, Braiding.boundary_apply, hu', hw', smul_mul']
  group

/-- The coherence of the product of `(p, u)` and of a `1`-cocycle `(q, w)` is equivalent to the
coherence of `u`. -/
private theorem mulDefect_mul_iff (B : M.Braiding) [M.IsEquivariant G] [B.IsEquivariant G]
    {p q : G → H} {u w : G → G → T}
    (hu : ∀ g k, M.boundary (u g k) * p (g * k) = p g * g • p k)
    (hw : ∀ g k, M.boundary (w g k) * q (g * k) = q g * g • q k)
    (hw' : ∀ g k l, M.act (q g) (g • w k l) * w g (k * l) = w g k * w (g * k) l) (g k l : G) :
    M.act (p g * q g) (g • mulDefect B p q u w k l) * mulDefect B p q u w g (k * l) =
        mulDefect B p q u w g k * mulDefect B p q u w (g * k) l ↔
      M.act (p g) (g • u k l) * u g (k * l) = u g k * u (g * k) l := by
  have hU1 : M.boundary (g • u k l) * g • p (k * l) = g • p k * (g * k) • p l := by
    rw [IsEquivariant.boundary_smul, ← smul_mul', hu, smul_mul', smul_smul]
  simp only [mulDefect, smul_mul', IsEquivariant.smul_act, Braiding.IsEquivariant.smul_apply,
    smul_smul]
  -- The variables of the three helpers are spelled out in their docstrings.
  rw [show g * (k * l) = g * k * l from (mul_assoc g k l).symm,
    B.coherence_left_aux _ _ _ _ _ _ _ _ _ _ _ hU1,
    B.coherence_right_aux _ _ _ _ _ _ _ _ _ _ _ _ _ (hu g k) (hu (g * k) l) (hw' g k l),
    B.coherence_braiding_aux _ _ _ _ _ _ _ (hw g k), mul_assoc g k l]
  rw [mul_left_inj, mul_right_inj]

/-- The defect `(g, k) ↦ (p g)⁻¹ • (g • p k)⁻¹ • {p g, g • p k} * (p (g * k))⁻¹ • (u g k)⁻¹` of
the inverse of a `1`-cocycle `(p, u)`. -/
private def invDefect (B : M.Braiding) (p : G → H) (u : G → G → T) (g k : G) : T :=
  M.act ((p g)⁻¹ * (g • p k)⁻¹) (B (p g) (g • p k)) * M.act (p (g * k))⁻¹ (u g k)⁻¹

omit [MulDistribMulAction G T] in
/-- The product of the inverse of `(p, u)` and of `(p, u)` has trivial defect. -/
private theorem mulDefect_invDefect (B : M.Braiding) (p : G → H) (u : G → G → T) (g k : G) :
    mulDefect B (fun g ↦ (p g)⁻¹) p (invDefect B p u) u g k = 1 := by
  simp only [mulDefect, invDefect, smul_inv', B.apply_inv_right, map_mul, map_inv,
    MulAut.mul_apply]
  group

omit [MulDistribMulAction G T] in
private theorem boundary_invDefect (B : M.Braiding) {p : G → H} {u : G → G → T}
    (hu : ∀ g k, M.boundary (u g k) * p (g * k) = p g * g • p k) (g k : G) :
    M.boundary (invDefect B p u g k) * (p (g * k))⁻¹ = (p g)⁻¹ * g • (p k)⁻¹ := by
  have hu' : M.boundary (u g k) = p g * g • p k * (p (g * k))⁻¹ := by
    rw [← hu]; group
  simp only [invDefect, map_mul M.boundary, map_inv M.boundary, boundary_act,
    Braiding.boundary_apply, hu', smul_inv']
  group

variable [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace H] [DiscreteTopology T]
  [DiscreteTopology H] [ContinuousMul G] [ContinuousSMul G H] [M.IsEquivariant G]
  (B : M.Braiding) [B.IsEquivariant G]

/-- The **product** of two `1`-cocycles `(p, u)` and `(q, w)` of a crossed module with a braiding
`{-, -}` compatible with the action of `G`: the map `g ↦ p g * q g` with the defect
`(g, k) ↦ p g • {q g, g • p k} * u g k * p (g * k) • w g k`. -/
def mul (z w : OneCocycle G M) : OneCocycle G M where
  cochain g := z.cochain g * w.cochain g
  defect := mulDefect B z.cochain w.cochain z.defect w.defect
  continuous_cochain := z.continuous_cochain.mul w.continuous_cochain
  continuous_defect := by
    have hz := z.continuous_cochain
    exact (((continuous_of_discreteTopology (f := fun y : H × H × H ↦
      M.act y.1 (B y.2.1 y.2.2))).comp ((hz.comp continuous_fst).prodMk
        ((w.continuous_cochain.comp continuous_fst).prodMk
          (continuous_fst.smul (hz.comp continuous_snd))))).mul z.continuous_defect).mul
      ((continuous_of_discreteTopology (f := fun y : H × T ↦ M.act y.1 y.2)).comp
        ((hz.comp continuous_mul).prodMk w.continuous_defect))
  boundary_defect := boundary_mulDefect B z.boundary_defect_mul w.boundary_defect_mul
  defect_mul g k l := (mulDefect_mul_iff B z.boundary_defect_mul w.boundary_defect_mul
    w.defect_mul g k l).mpr (z.defect_mul g k l)

@[simp]
theorem mul_cochain (z w : OneCocycle G M) (g : G) :
    (z.mul B w).cochain g = z.cochain g * w.cochain g :=
  (rfl)

@[simp]
theorem mul_defect (z w : OneCocycle G M) (g k : G) :
    (z.mul B w).defect g k = M.act (z.cochain g) (B (w.cochain g) (g • z.cochain k)) *
      z.defect g k * M.act (z.cochain (g * k)) (w.defect g k) :=
  (rfl)

/-- The trivial `1`-cocycle is a left identity for the product. -/
@[simp]
protected theorem one_mul (z : OneCocycle G M) : (1 : OneCocycle G M).mul B z = z := by
  ext <;> simp

/-- The trivial `1`-cocycle is a right identity for the product. -/
@[simp]
protected theorem mul_one (z : OneCocycle G M) : z.mul B 1 = z := by
  ext <;> simp

/-- The product of `1`-cocycles is associative. -/
protected theorem mul_assoc (z w y : OneCocycle G M) :
    (z.mul B w).mul B y = z.mul B (w.mul B y) := by
  refine OneCocycle.ext (funext fun g ↦ ?_) (funext₂ fun g k ↦ ?_)
  · simp [mul_assoc]
  · simp only [mul_defect, mul_cochain, smul_mul']
    exact B.mul_assoc_aux _ _ _ _ _ _ _ _ _ _ (z.boundary_defect_mul g k)

/-- The **inverse** of a `1`-cocycle `(p, u)` for the product given by a braiding `{-, -}`: the map
`g ↦ (p g)⁻¹` with the defect
`(g, k) ↦ ((p g)⁻¹ * (g • p k)⁻¹) • {p g, g • p k} * (p (g * k))⁻¹ • (u g k)⁻¹`. -/
def inv (z : OneCocycle G M) : OneCocycle G M where
  cochain g := (z.cochain g)⁻¹
  defect := invDefect B z.cochain z.defect
  continuous_cochain := z.continuous_cochain.inv
  continuous_defect := by
    have hz := z.continuous_cochain
    exact (continuous_of_discreteTopology (f := fun y : (H × H) × H × T ↦
      M.act (y.1.1⁻¹ * y.1.2⁻¹) (B y.1.1 y.1.2) * M.act y.2.1⁻¹ y.2.2⁻¹)).comp
      (((hz.comp continuous_fst).prodMk (continuous_fst.smul (hz.comp continuous_snd))).prodMk
        ((hz.comp continuous_mul).prodMk z.continuous_defect))
  boundary_defect g k := by
    rw [inv_inv, ← boundary_invDefect B z.boundary_defect_mul g k, inv_mul_cancel_right]
  defect_mul g k l := (mulDefect_mul_iff B (p := fun g ↦ (z.cochain g)⁻¹)
    (fun g k ↦ by rw [boundary_invDefect B z.boundary_defect_mul g k])
    z.boundary_defect_mul z.defect_mul g k l).mp (by simp [mulDefect_invDefect])

@[simp]
theorem inv_cochain (z : OneCocycle G M) (g : G) : (z.inv B).cochain g = (z.cochain g)⁻¹ :=
  (rfl)

@[simp]
theorem inv_defect (z : OneCocycle G M) (g k : G) :
    (z.inv B).defect g k = M.act ((z.cochain g)⁻¹ * (g • z.cochain k)⁻¹)
      (B (z.cochain g) (g • z.cochain k)) * M.act (z.cochain (g * k))⁻¹ (z.defect g k)⁻¹ :=
  (rfl)

/-- The inverse of a `1`-cocycle is a left inverse for the product. -/
@[simp]
protected theorem inv_mul_cancel (z : OneCocycle G M) : (z.inv B).mul B z = 1 := by
  refine OneCocycle.ext (funext fun g ↦ ?_) (funext₂ fun g k ↦ ?_)
  · simp
  · exact mulDefect_invDefect B z.cochain z.defect g _

end OneCocycle

namespace H1

variable [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace H] [DiscreteTopology T]
  [DiscreteTopology H] [ContinuousMul G] [ContinuousSMul G H] [M.IsEquivariant G]
  (B : M.Braiding) [B.IsEquivariant G]

/-- If `z'` is the gauge of `z` by `v`, then the product of `z'` and `w` is the gauge of the product
of `z` and `w` by `v`, so the two products have the same class. -/
private theorem mk_mul_eq_mk_mul_of_gauge {z z' : OneCocycle G M} (v : C(G, T))
    (hp : ∀ g, z'.cochain g = M.boundary (v g) * z.cochain g)
    (hu : ∀ g k, z'.defect g k = v g * M.act (z.cochain g) (g • v k) * z.defect g k *
      (v (g * k))⁻¹) (w : OneCocycle G M) :
    mk (z.mul B w) = mk (z'.mul B w) := by
  refine mk_eq_mk_of_gauge v (fun g ↦ ?_) (fun g k ↦ ?_)
  · simp [hp, mul_assoc]
  · simp only [OneCocycle.mul_defect, OneCocycle.mul_cochain, hp, hu, smul_mul',
      ← IsEquivariant.boundary_smul, B.apply_boundary_mul_right, act_boundary_mul]
    simp only [map_mul, map_inv, MulAut.mul_apply]
    group

/-- **Twisting is multiplying by a twisted trivial `1`-cocycle**: the twist of `(p, u)` by `a` is
the gauge by `g ↦ {a⁻¹, p g}` of the product of `(p, u)` and the twist of the trivial `1`-cocycle
by `a`. -/
private theorem twist_eq_gauge_mul (z : OneCocycle G M) (a : H) :
    (∀ g, (z.twist a).cochain g = M.boundary (B a⁻¹ (z.cochain g)) *
      (z.mul B ((1 : OneCocycle G M).twist a)).cochain g) ∧
    ∀ g k, (z.twist a).defect g k = B a⁻¹ (z.cochain g) *
      M.act ((z.mul B ((1 : OneCocycle G M).twist a)).cochain g) (g • B a⁻¹ (z.cochain k)) *
      (z.mul B ((1 : OneCocycle G M).twist a)).defect g k * (B a⁻¹ (z.cochain (g * k)))⁻¹ := by
  refine ⟨fun g ↦ ?_, fun g k ↦ ?_⟩
  · simp only [OneCocycle.twist_cochain, OneCocycle.mul_cochain, OneCocycle.one_cochain,
      Braiding.boundary_apply]
    group
  · -- `a⁻¹ • u g k` is `{a⁻¹, p g} * p g • {a⁻¹, g • p k} * u g k * {a⁻¹, p (g * k)}⁻¹`.
    have hc (t : T) : M.act (z.cochain g * g • z.cochain k) (M.act (z.cochain (g * k))⁻¹ t) =
        z.defect g k * t * (z.defect g k)⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, ← z.boundary_defect, act_boundary]
    have h := B.apply_boundary_right a⁻¹ (z.defect g k)
    rw [z.boundary_defect, B.apply_mul_right, B.apply_mul_right, B.apply_inv_right, hc,
      eq_mul_inv_iff_mul_eq] at h
    have ht : ((1 : OneCocycle G M).twist a).defect g k = 1 := by simp
    rw [OneCocycle.twist_defect, ← h]
    simp only [OneCocycle.mul_defect, OneCocycle.mul_cochain, OneCocycle.twist_cochain, ht,
      OneCocycle.one_cochain, mul_one, MulEquiv.map_one, Braiding.IsEquivariant.smul_apply,
      smul_inv']
    simp only [B.apply_inv_left, B.apply_mul_left, map_mul, map_inv, MulAut.mul_apply,
      MulAut.apply_inv_self]
    group

/-- The product of a twist of `z` by `a` and of `w` has the class of the product of `z`, the twist
of the trivial `1`-cocycle by `a`, and `w`. -/
private theorem mk_twist_mul (z : OneCocycle G M) (a : H) (w : OneCocycle G M) :
    mk ((z.twist a).mul B w) = mk ((z.mul B ((1 : OneCocycle G M).twist a)).mul B w) :=
  (mk_mul_eq_mk_mul_of_gauge B ⟨fun g ↦ B a⁻¹ (z.cochain g),
    continuous_of_discreteTopology.comp z.continuous_cochain⟩
    (twist_eq_gauge_mul B z a).1 (twist_eq_gauge_mul B z a).2 w).symm

/-- A twist of a `1`-cocycle by `a` has the class of its product with the twist of the trivial
`1`-cocycle by `a`. -/
private theorem mk_mul_twist_one (z : OneCocycle G M) (a : H) :
    mk (z.mul B ((1 : OneCocycle G M).twist a)) = mk (z.twist a) := by
  simpa using (mk_twist_mul B z a 1).symm

variable [B.IsSymmetric]

/-- **The product of `1`-cocycles is commutative up to a gauge** for a symmetric braiding: the
product of `(q, w)` and `(p, u)` is the gauge of the product of `(p, u)` and `(q, w)` by
`g ↦ {q g, p g}`, so the products in either order have the same class. -/
theorem mk_mul_comm (z w : OneCocycle G M) : mk (z.mul B w) = mk (w.mul B z) := by
  refine mk_eq_mk_of_gauge ⟨fun g ↦ B (w.cochain g) (z.cochain g),
    (continuous_of_discreteTopology (f := fun y : H × H ↦ B y.1 y.2)).comp
      (w.continuous_cochain.prodMk z.continuous_cochain)⟩ (fun g ↦ ?_) (fun g k ↦ ?_)
  · simp only [OneCocycle.mul_cochain, ContinuousMap.coe_mk, Braiding.boundary_apply]
    group
  · -- Express `{p (g * k), q (g * k)}` through `{p g * g • p k, q g * g • q k}`.
    have h := B.apply_boundary_mul_boundary_mul (z.defect g k) (w.defect g k)
      (z.cochain (g * k)) (w.cochain (g * k))
    rw [z.boundary_defect_mul, w.boundary_defect_mul] at h
    have h' := B.mul_comm_aux (z.cochain g) (w.cochain g) (g • z.cochain k) (g • w.cochain k)
    simp only [OneCocycle.mul_defect, OneCocycle.mul_cochain, ContinuousMap.coe_mk,
      Braiding.IsEquivariant.smul_apply, Braiding.IsSymmetric.apply_swap B (z.cochain (g * k)),
      inv_inv]
    rw [← h', h]
    simp only [map_mul, map_inv, MulAut.mul_apply]
    group

/-- The class of a product of `1`-cocycles only depends on the class of its first factor. -/
private theorem mk_mul_eq_mk_mul_left {z z' : OneCocycle G M} (h : mk z = mk z')
    (w : OneCocycle G M) : mk (z.mul B w) = mk (z'.mul B w) := by
  obtain ⟨a, v, hp, hu⟩ := mk_eq_mk_iff.mp h
  rw [← mk_mul_eq_mk_mul_of_gauge B (z := z.twist a) (z' := z') v (fun g ↦ by simp [hp])
    (fun g k ↦ by simp [hu])]
  -- Twisting by `a` is multiplying by the twist `t` of the trivial `1`-cocycle, and the products
  -- `z * t * w`, `w * z * t` and `w * z` are cohomologous.
  set t := (1 : OneCocycle G M).twist a
  symm
  calc mk ((z.twist a).mul B w) = mk ((z.mul B t).mul B w) := mk_twist_mul B z a w
    _ = mk ((w.mul B z).mul B t) := by rw [mk_mul_comm, OneCocycle.mul_assoc]
    _ = mk ((w.mul B z).twist a) := by rw [mk_mul_twist_one]
    _ = mk (z.mul B w) := by rw [mk_twist, mk_mul_comm]

/-- The class of a product of `1`-cocycles only depends on the classes of the factors. -/
theorem mk_mul_eq_mk_mul {z z' w w' : OneCocycle G M} (hz : mk z = mk z') (hw : mk w = mk w') :
    mk (z.mul B w) = mk (z'.mul B w') := by
  rw [mk_mul_eq_mk_mul_left B hz, mk_mul_comm, mk_mul_eq_mk_mul_left B hw, mk_mul_comm]

/-- The class of the inverse of a `1`-cocycle only depends on the class of the `1`-cocycle. -/
theorem mk_inv_eq_mk_inv {z z' : OneCocycle G M} (h : mk z = mk z') :
    mk (z.inv B) = mk (z'.inv B) := by
  have h' : mk (z'.mul B (z'.inv B)) = mk 1 := by rw [mk_mul_comm, OneCocycle.inv_mul_cancel]
  calc mk (z.inv B) = mk ((z.inv B).mul B (z'.mul B (z'.inv B))) := by
        rw [mk_mul_eq_mk_mul B rfl h', OneCocycle.mul_one]
    _ = mk (((z.inv B).mul B z).mul B (z'.inv B)) := by
        rw [← OneCocycle.mul_assoc, mk_mul_eq_mk_mul B (mk_mul_eq_mk_mul B rfl h.symm) rfl]
    _ = mk (z'.inv B) := by rw [OneCocycle.inv_mul_cancel, OneCocycle.one_mul]

/-- The product of classes in `H¹(G, T → H)`, descended from the product of `1`-cocycles. -/
private def mulAux (x y : H1 G M) : H1 G M :=
  lift (fun z ↦ lift (fun w ↦ mk (z.mul B w)) (fun _ _ h ↦
      mk_mul_eq_mk_mul B rfl (mk_eq_mk_iff.mpr h)) y)
    (fun z z' h ↦ by
      induction y using induction_on with | mk w =>
      rw [lift_mk, lift_mk]
      exact mk_mul_eq_mk_mul B (mk_eq_mk_iff.mpr h) rfl) x

private theorem mulAux_mk (z w : OneCocycle G M) : mulAux B (mk z) (mk w) = mk (z.mul B w) := by
  rw [mulAux, lift_mk, lift_mk]

/-- The inverse of classes in `H¹(G, T → H)`, descended from the inverse of `1`-cocycles. -/
private def invAux (x : H1 G M) : H1 G M :=
  lift (fun z ↦ mk (z.inv B))
    (fun _ _ h ↦ mk_inv_eq_mk_inv B (mk_eq_mk_iff.mpr h)) x

private theorem invAux_mk (z : OneCocycle G M) : invAux B (mk z) = mk (z.inv B) :=
  lift_mk _ _ z

private theorem mulAux_assoc (x y w : H1 G M) :
    mulAux B (mulAux B x y) w = mulAux B x (mulAux B y w) := by
  induction x using induction_on with | mk z =>
  induction y using induction_on with | mk z' =>
  induction w using induction_on with | mk z'' =>
  simp only [mulAux_mk, OneCocycle.mul_assoc]

private theorem mulAux_comm (x y : H1 G M) : mulAux B x y = mulAux B y x := by
  induction x using induction_on with | mk z =>
  induction y using induction_on with | mk z' =>
  rw [mulAux_mk, mulAux_mk, mk_mul_comm]

private theorem one_mulAux (x : H1 G M) : mulAux B 1 x = x := by
  induction x using induction_on with | mk z =>
  rw [one_def, mulAux_mk, OneCocycle.one_mul]

private theorem invAux_mulAux (x : H1 G M) : mulAux B (invAux B x) x = 1 := by
  induction x using induction_on with | mk z =>
  rw [invAux_mk, mulAux_mk, OneCocycle.inv_mul_cancel, mk_one]

/-- The **commutative group structure** on `H¹(G, T → H)` of a crossed module with a symmetric
braiding compatible with the action of `G`: the product and the inverse of classes are the classes
of the product `TauCeti.CrossedModule.OneCocycle.mul` and of the inverse
`TauCeti.CrossedModule.OneCocycle.inv` of `1`-cocycles, and the identity is the base point. -/
@[instance_reducible]
def commGroupOfBraiding : CommGroup (H1 G M) where
  mul := mulAux B
  one := 1
  inv := invAux B
  mul_assoc := mulAux_assoc B
  one_mul := one_mulAux B
  mul_one x := (mulAux_comm B x 1).trans (one_mulAux B x)
  inv_mul_cancel := invAux_mulAux B
  mul_comm := mulAux_comm B

/-- The identity of the group structure on `H¹(G, T → H)` is the base point, the class of the
trivial `1`-cocycle. The instance is given explicitly because, under
`letI := commGroupOfBraiding B`, the literal `(1 : H1 G M)` elaborates to the base point. -/
theorem one_eq_mk_one :
    @OfNat.ofNat (H1 G M) 1 (@One.toOfNat1 _ (commGroupOfBraiding (G := G) B).toOne) = mk 1 :=
  (rfl)

/-- The class of the product of two `1`-cocycles is the product of their classes in
`H¹(G, T → H)`. -/
theorem mk_mul (z w : OneCocycle G M) :
    letI := commGroupOfBraiding (G := G) B
    mk (z.mul B w) = mk z * mk w :=
  (mulAux_mk B z w).symm

/-- The class of the inverse of a `1`-cocycle is the inverse of its class in `H¹(G, T → H)`. -/
theorem mk_inv (z : OneCocycle G M) :
    letI := commGroupOfBraiding (G := G) B
    mk (z.inv B) = (mk z)⁻¹ :=
  (invAux_mk B z).symm

end H1

section Functoriality

variable {G' T' H' : Type*} [Group G'] [TopologicalSpace G'] [Group T'] [TopologicalSpace T']
  [Group H'] [TopologicalSpace H'] [MulDistribMulAction G' T'] [MulDistribMulAction G' H']
  {M' : CrossedModule T' H'} [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace H]
  [DiscreteTopology T] [DiscreteTopology H] [ContinuousMul G] [ContinuousSMul G H]
  [M.IsEquivariant G] [DiscreteTopology T'] [DiscreteTopology H'] [ContinuousMul G']
  [ContinuousSMul G' H'] [M'.IsEquivariant G'] (B : M.Braiding) [B.IsEquivariant G]
  (B' : M'.Braiding) [B'.IsEquivariant G'] (ψ : G' →ₜ* G) (f : M.Hom M')
  (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t)
  (hr : ∀ (g : G') (h : H), f.right (ψ g • h) = g • f.right h) (hc : Continuous f.right)

/-- A compatible pair whose morphism of crossed modules carries the braiding `B` to the braiding
`B'` sends the product of two `1`-cocycles to the product of their images. -/
theorem OneCocycle.map_mul (hB : ∀ x y, f.left (B x y) = B' (f.right x) (f.right y))
    (z w : OneCocycle G M) :
    (z.mul B w).map ψ f hl hr hc = (z.map ψ f hl hr hc).mul B' (w.map ψ f hl hr hc) := by
  ext <;> simp [hB, hr]

variable [B.IsSymmetric] [B'.IsSymmetric]

/-- **Functoriality of the group structure**: the map `H¹(G, T → H) → H¹(G', T' → H')` induced by
a compatible pair whose morphism of crossed modules carries the symmetric braiding `B` to the
symmetric braiding `B'` is a homomorphism for the group structures they define. -/
theorem H1.map_mul (hB : ∀ x y, f.left (B x y) = B' (f.right x) (f.right y)) (x y : H1 G M) :
    letI := H1.commGroupOfBraiding (G := G) B
    letI := H1.commGroupOfBraiding (G := G') B'
    H1.map ψ f hl hr hc (x * y) = H1.map ψ f hl hr hc x * H1.map ψ f hl hr hc y := by
  induction x using H1.induction_on with | mk z =>
  induction y using H1.induction_on with | mk w =>
  simp only [← H1.mk_mul, H1.map_mk, OneCocycle.map_mul B B' ψ f hl hr hc hB]

/-- The map `H¹(G, T → H) → H¹(G', T' → H')` induced by a compatible pair whose morphism of
crossed modules carries the symmetric braiding `B` to the symmetric braiding `B'`, bundled as a
homomorphism for the group structures they define. -/
def H1.mapHom (hB : ∀ x y, f.left (B x y) = B' (f.right x) (f.right y)) :
    letI := H1.commGroupOfBraiding (G := G) B
    letI := H1.commGroupOfBraiding (G := G') B'
    H1 G M →* H1 G' M' :=
  letI := H1.commGroupOfBraiding (G := G) B
  letI := H1.commGroupOfBraiding (G := G') B'
  { toFun := H1.map ψ f hl hr hc
    map_one' := H1.map_one ψ f hl hr hc
    map_mul' := H1.map_mul B B' ψ f hl hr hc hB }

/-- The bundled homomorphism `TauCeti.CrossedModule.H1.mapHom` is the induced map
`TauCeti.CrossedModule.H1.map`. -/
@[simp]
theorem H1.coe_mapHom (hB : ∀ x y, f.left (B x y) = B' (f.right x) (f.right y)) :
    letI := H1.commGroupOfBraiding (G := G) B
    letI := H1.commGroupOfBraiding (G := G') B'
    ⇑(H1.mapHom B B' ψ f hl hr hc hB) = H1.map ψ f hl hr hc :=
  (rfl)

end Functoriality

end CrossedModule

end TauCeti
