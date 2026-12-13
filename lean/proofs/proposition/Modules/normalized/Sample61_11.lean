import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 82900017200 =
      [0, 4241997760, 6104338240, 12260408160, 15778162400, 24934669760, 26383156800, 40505905440, 41540539040, 50955704800, 51576484960, 53438825440, 56284067840, 56490994560, 56542726240, 56542726240, 89495806400, 92185853760, 107964016160, 120431351040, 122707544960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 11 82900017200 = 32953080160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 11 0 32953080160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 11 1 32953080160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 11 2 32953080160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 11 3 32953080160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 11 4 32953080160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 11 5 32953080160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 11 6 32953080160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 11 7 32953080160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 11 8 32953080160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 11 9 32953080160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 11 10 32953080160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 11 11 32953080160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 11 12 32953080160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 11 13 32953080160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 11 14 32953080160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 11 15 32953080160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 11 16 32953080160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 11 17 32953080160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 11 18 32953080160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 11 19 32953080160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 11 20 32953080160 = true := by
  decide +kernel

theorem exactSample_61_11 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32953080160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 11 (by decide) 32953080160 82900017200 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
