module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace Mathoverflow271680

universe u v

/-- `G` is Bohr-compact: it has an injective continuous homomorphism into a compact Hausdorff
group, and every continuous homomorphism from `G` into a compact Hausdorff group has compact
image. -/
def BohrCompact (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  (∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (h : G →* H),
      Continuous h ∧ Function.Injective h) ∧
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h)

/-- `G` is complete: every Cauchy filter of the group uniformity converges. -/
def IsCompleteGroup (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ nhds (1 : G), ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U) →
    ∃ x : G, F ≤ nhds x

/-- Disproof of MathOverflow 271680 (Taras Banakh, 2017) in every universe `Type u`: not every
complete, Bohr-compact Abelian topological group is compact. -/
theorem mathoverflow_271680 :
    ¬ (∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G],
        IsCompleteGroup G → BohrCompact G → CompactSpace G) := by
  sorry

/-- Metrizable Boolean strengthening: in every universe `Type u`, there exists a complete,
metrizable, Bohr-compact, non-compact Abelian topological group of exponent `2` whose continuous
homomorphisms into any compact Hausdorff topological group `K : Type v` have compact range. -/
theorem exists_metrizable_bohrCompact_noncompact :
    ∃ (G : Type u) (_ : CommGroup G) (_ : MetricSpace G),
      IsTopologicalGroup G ∧ (∀ x : G, x * x = 1) ∧
      IsCompleteGroup G ∧ BohrCompact G ∧ ¬ CompactSpace G ∧
      ∀ (K : Type v) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
        [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h) := by
  sorry

end Mathoverflow271680
