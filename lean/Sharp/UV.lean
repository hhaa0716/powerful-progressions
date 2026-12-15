import Sharp.Base

namespace Sharp
def uv : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a + b, a)
  | n+1, a, b =>
      ((uv n a b).1 * (uv n (a+b) b).2, (uv n a b).2 * (uv n (a+b) b).1)

end Sharp
