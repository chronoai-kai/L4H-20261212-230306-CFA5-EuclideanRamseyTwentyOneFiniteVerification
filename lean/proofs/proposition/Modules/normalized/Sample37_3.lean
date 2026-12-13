import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 29099070000 =
      [0, 0, 9311702400, 9311702400, 20485745280, 20485745280, 25141596480, 25141596480, 26072766720, 26072766720, 44696171520, 44696171520, 56335799520, 56335799520, 58663725120, 58663725120, 67044257280, 67044257280, 69837768000, 78683885280, 78683885280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 3 29099070000 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 3 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 3 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 3 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 3 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 3 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 3 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 3 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 3 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 3 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 3 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 3 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 3 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 3 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 3 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 3 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 3 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 3 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 3 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 3 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 3 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 3 20 18623404800 = true := by
  decide +kernel

theorem exactSample_37_3 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 3 (by decide) 18623404800 29099070000 ?_ witnessGap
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
