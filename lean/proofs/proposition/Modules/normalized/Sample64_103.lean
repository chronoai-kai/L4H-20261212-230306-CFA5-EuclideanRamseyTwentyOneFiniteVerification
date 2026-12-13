import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (103 * (maximumGapScale / 10) : ℕ) 88461172800 =
      [0, 1163962800, 7449361920, 12338005680, 21416915520, 25141596480, 25141596480, 36548431920, 44696171520, 58896517680, 92418646320, 92418646320, 95910534720, 104291066880, 111740428800, 114766732080, 131527796400, 141537876480, 142701839280, 144331387200, 148288860720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 103 88461172800 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 103 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 103 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 103 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 103 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 103 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 103 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 103 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 103 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 103 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 103 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 103 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 103 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 103 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 103 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 103 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 103 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 103 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 103 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 103 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 103 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 103 20 33522128640 = true := by
  decide +kernel

theorem exactSample_64_103 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((103 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 103 (by decide) 33522128640 88461172800 ?_ witnessGap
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
