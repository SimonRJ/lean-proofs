import Colourings
namespace Stanley22
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
theorem proper_count : (colourings line vertices).length = 5376 := by decide +kernel
#print axioms proper_count
end Stanley22
