module

public import Periods.Append
public import Periods.Rows7

@[expose] public section
namespace Periods.Rows7

theorem n0_0 : Piece 95597 2 7 2 3414 16 16 326846143 := Piece.append 3414 326846143 b0 b1 (by decide +kernel) (by decide +kernel)

theorem table : Piece 95597 2 7 2 3414 16 16 326846143 := n0_0

end Periods.Rows7
end
