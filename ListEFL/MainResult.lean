module

public import ListEFL.Reduction
public import ListEFL.RepairComplete
public import ListEFL.FlowAlternative

@[expose] public section
namespace ListEFL

/-- The list Erdős–Faber–Lovász theorem for bounded codegree. One order
threshold works for all positive multiplicities. The edge copies can
include singletons and empty sets. -/
theorem bounded_codegree : BoundedCodegree :=
  Repair.reduce Flow.Division.fractional

/-- Theorem 1.1 with all edge sizes at least two. -/
theorem uniform_core : UniformCore :=
  uniform_iff_core.mp bounded_codegree

/-- The linear case answers a longstanding question of Faber for all sufficiently large n. -/
theorem large_faber : LargeFaber :=
  faber_of_bounded bounded_codegree

end ListEFL
