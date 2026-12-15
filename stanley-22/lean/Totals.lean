import Second

namespace Stanley22
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
theorem second_count : (colourings line other).length = 7680 := by decide +kernel
#print axioms second_count
end Stanley22
