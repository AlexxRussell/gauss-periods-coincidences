module

public import Periods.Finish
public import Periods.Table7
public import Periods.Table6
public import Periods.Table5

@[expose] public section
namespace Periods

theorem five : CollisionAt 5 := exhibit5 Rows5.table
theorem six : CollisionAt 6 := exhibit6 Rows6.table
theorem seven : CollisionAt 7 := exhibit7 Rows7.table

theorem partOne : CollisionAt 5 ∧ CollisionAt 6 ∧ CollisionAt 7 :=
  ⟨five, six, seven⟩

end Periods
end
