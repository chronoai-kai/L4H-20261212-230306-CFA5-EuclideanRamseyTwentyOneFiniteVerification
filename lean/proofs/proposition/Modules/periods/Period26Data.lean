import TableIntervals

def accepted26 : List (ℕ × ℤ) :=
  [(2,13967553600),
  (3,13967553600),
  (10,13967553600),
  (42,13036383360),
  (88,13036383360),
  (120,13967553600),
  (127,13967553600),
  (128,13967553600)]

def rejected26_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,55870214400),
  (4,11639628000),
  (5,34850415600),
  (6,22813670880),
  (7,26305559280),
  (8,23279256000),
  (9,48886437600),
  (11,24520816320),
  (12,24041122560),
  (13,0),
  (14,5121436320),
  (15,1163962800),
  (16,39109150080),
  (17,41902660800),
  (18,6983776800),
  (19,2327925600),
  (20,0),
  (21,2793510720),
  (22,48886437600)]

def rejected26_1 : List (ℕ × ℤ) :=
  [(23,41627542320),
  (24,9311702400),
  (25,23385070800),
  (26,6052606560),
  (27,18002624640),
  (28,3724680960),
  (29,6285399120),
  (30,36249127200),
  (31,1263731040),
  (32,17692234560),
  (33,13036383360),
  (34,23279256000),
  (35,15554775600),
  (36,6602843520),
  (37,465585120),
  (38,21261720480),
  (39,3026303280),
  (40,25607181600),
  (41,232792560),
  (43,31892580720)]

def rejected26_2 : List (ℕ × ℤ) :=
  [(44,6983776800),
  (45,22115293200),
  (46,19088989920),
  (47,1396755360),
  (48,3841077240),
  (49,44230586400),
  (50,2327925600),
  (51,4655851200),
  (52,0),
  (53,7682154480),
  (54,620780160),
  (55,40971490560),
  (56,3259095840),
  (57,3259095840),
  (58,5587021440),
  (59,19660389840),
  (60,0),
  (61,16761064320),
  (62,2327925600),
  (63,9311702400)]

def rejected26_3 : List (ℕ × ℤ) :=
  [(64,34918884000),
  (65,0),
  (66,55870214400),
  (67,20951330400),
  (68,1862340480),
  (69,9777287520),
  (70,2327925600),
  (71,10602642960),
  (72,4190266080),
  (73,465585120),
  (74,931170240),
  (75,38643564960),
  (76,24365621280),
  (77,22580878320),
  (78,6052606560),
  (79,1862340480),
  (80,0),
  (81,46558512000),
  (82,26421955560),
  (83,1862340480)]

def rejected26_4 : List (ℕ × ℤ) :=
  [(84,11174042880),
  (85,8147739600),
  (86,2793510720),
  (87,38876357520),
  (89,7682154480),
  (90,4655851200),
  (91,3026303280),
  (92,9001312320),
  (93,3724680960),
  (94,8930769120),
  (95,8570998800),
  (96,6983776800),
  (97,17226649440),
  (98,12570798240),
  (99,3126071520),
  (100,43232904000),
  (101,3957473520),
  (102,26538351840),
  (103,9622092480),
  (104,0)]

def rejected26_5 : List (ℕ × ℤ) :=
  [(105,6877962000),
  (106,9777287520),
  (107,43955467920),
  (108,41902660800),
  (109,27469522080),
  (110,2327925600),
  (111,10242872640),
  (112,23279256000),
  (113,48886437600),
  (114,36781224480),
  (115,3491888400),
  (116,4655851200),
  (117,0),
  (118,6221910240),
  (119,620780160),
  (121,41902660800),
  (122,6983776800),
  (123,698377680),
  (124,1862340480),
  (125,51145894800)]

def rejected26_6 : List (ℕ × ℤ) :=
  [(126,18623404800),
  (129,34918884000)]

def rejected26 : List (ℕ × ℤ) := rejected26_0 ++ rejected26_1 ++ rejected26_2 ++ rejected26_3 ++ rejected26_4 ++ rejected26_5 ++ rejected26_6

theorem checked_keys_26 : (accepted26.map Prod.fst).toFinset ∪
    (rejected26.map Prod.fst).toFinset = Finset.range (5*26) := by
  decide +kernel

theorem period_card_26 : (tablePeriodIntervals 26 accepted26).card = 8 := by
  decide +kernel

theorem admissible_26 : ∀ entry ∈ accepted26, tableEntryAdmissible 26 entry := by
  intro entry member
  simp only [accepted26, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 26 rejected26_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 26 rejected26_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 26 rejected26_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 26 rejected26_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 26 rejected26_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 26 rejected26_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 26 rejected26_6 = true := by
  decide +kernel

theorem checked_rejections_26 : ∀ entry ∈ rejected26,
    (((26-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((26 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 26 (by decide)
  simp only [rejected26, rejectionChecks_append,
    show (rejectionChecks 26 rejected26_0) = true from rejection_0, show (rejectionChecks 26 rejected26_1) = true from rejection_1, show (rejectionChecks 26 rejected26_2) = true from rejection_2, show (rejectionChecks 26 rejected26_3) = true from rejection_3, show (rejectionChecks 26 rejected26_4) = true from rejection_4, show (rejectionChecks 26 rejected26_5) = true from rejection_5, show (rejectionChecks 26 rejected26_6) = true from rejection_6, Bool.and_true]
