import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 465585120 (.node 387987600 (.node 336255920 (.leaf 232792560) .empty) (.leaf 399072960)) (.node 698377680 (.leaf 624864240) (.leaf 775975200))) (.node 1191350160 (.node 1056520080 (.leaf 964426320) (.leaf 1163962800)) (.node 1629547920 (.leaf 1215694480) (.leaf 1920538620))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2524903920 (.node 2310018480 (.leaf 2298826530) (.leaf 2494206000)) (.node 2677114440 (.leaf 2560718160) (.leaf 2715913200))) (.node 3065102040 (.node 3026303280 (.leaf 2909907000) (.leaf 3059559360)) (.node 3491888400 (.leaf 3173330160) (.leaf 3624912720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2040358320 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4888643760 (.node 4532608080 (.node 4023985680 (.node 3824449200 (.leaf 3778402320) .empty) (.leaf 4526522000)) (.node 4589339040 (.leaf 4578253680) (.leaf 4655851200))) (.node 5246786160 (.node 5121436320 (.leaf 4966241280) (.leaf 5154692400)) (.node 5381616240 (.leaf 5354228880) (.leaf 5405960560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6867380520 (.node 6489092610 (.node 6110804700 (.leaf 5819814000) (.leaf 6181935760)) (.node 6715170000 (.leaf 6684472080) (.leaf 6750984240))) (.node 7255368120 (.node 7216569360 (.leaf 7061374320) (.leaf 7249825440)) (.node 7371764400 (.leaf 7363596240) (.leaf 7682154480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5732516790 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3698815120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9078909840 (.node 8716788080 (.node 8014715280 (.node 7968668400 (.leaf 7889081200) .empty) (.leaf 8214251760)) (.node 8768519760 (.leaf 8722874160) (.leaf 8779605120))) (.node 9437052240 (.node 9311702400 (.leaf 9156507360) (.leaf 9344958480)) (.node 9571882320 (.leaf 9544494960) (.leaf 9596226640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10941250320 (.node 10372201840 (.node 10010080080 (.leaf 9922782870) (.leaf 10301070780)) (.node 10874738160 (.leaf 10811921120) (.leaf 10905436080))) (.node 11445634200 (.node 11251640400 (.leaf 11057646600) (.leaf 11406835440)) (.node 11872420560 (.leaf 11562030480) (.leaf 12027615600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9912062160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12978185220 (.node 12404517840 (.node 12204981360 (.node 12158934480 (.leaf 12079347280) .empty) (.leaf 12373819920)) (.node 12913140240 (.leaf 12907054160) (.leaf 12969871200))) (.node 13535224560 (.node 13346773440 (.leaf 13269175920) (.leaf 13501968480)) (.node 13734761040 (.leaf 13627318320) (.leaf 13967553600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15095702160 (.node 14491336860 (.node 14122748640 (.leaf 14113048950) (.leaf 14200346160)) (.node 15002187200 (.leaf 14562467920) (.leaf 15065004240))) (.node 15597101520 (.node 15247912680 (.leaf 15131516400) (.leaf 15441906480)) (.node 15713497800 (.leaf 15635900280) (.leaf 15752296560))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14102328240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12064132080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7837349520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17097320240 (.node 16395247440 (.node 16217881680 (.node 16062686640 (.leaf 16023887880) .empty) (.leaf 16254398160)) (.node 16594783920 (.leaf 16564086000) (.leaf 16650794160))) (.node 17459442000 (.node 17160137280 (.leaf 17103406320) (.leaf 17168451300)) (.node 17692234560 (.leaf 17537039520) (.leaf 17725490640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18752734000 (.node 18313014720 (.node 18157819680 (.leaf 17925027120) (.leaf 18303315030)) (.node 18681602940 (.leaf 18390612240) (.leaf 18689916960))) (.node 19321782480 (.node 19255270320 (.leaf 19192453280) (.leaf 19285968240)) (.node 19595656080 (.leaf 19438178760) (.leaf 19632172560))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17817584400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20718537840 (.node 20252952720 (.node 20097757680 (.node 19942562640 (.leaf 19826166360) .empty) (.leaf 20214153960)) (.node 20444664240 (.leaf 20408147760) (.leaf 20602141560))) (.node 21287586320 (.node 20785050000 (.leaf 20754352080) (.leaf 20841060240)) (.node 21358717380 (.leaf 21350403360) (.leaf 21649708080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 44795939760 (.node 22007850480 (.node 21882500640 (.leaf 21737005290) (.leaf 21915756720)) (.node 44596403280 (.leaf 22115293200) (.leaf 44642450160))) (.node 45361293120 (.node 44987162220 (.leaf 44928964080) (.leaf 45355750440)) (.node 45549744240 (.leaf 45394549200) (.leaf 45704939280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21727305600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19787367600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 46500313860 (.node 46126182960 (.node 46110834000 (.node 45926646480 (.leaf 45860134320) .empty) (.leaf 46122025950)) (.node 46377451120 (.leaf 46325719440) (.leaf 46380494160))) (.node 47256889680 (.node 47205158000 (.leaf 46791304560) (.leaf 47229502320)) (.node 47456426160 (.leaf 47364332400) (.leaf 47489682240))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 48786669360 (.node 48032864880 (.node 47795988240 (.leaf 47722474800) (.leaf 47955267360)) (.node 48188059920 (.leaf 48084596560) (.leaf 48420852480))) (.node 49119230160 (.node 48860571760 (.leaf 48832716240) (.leaf 48986205840)) (.node 49546016520 (.leaf 49177428300) (.leaf 49551559200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 47644877280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 50312292030 (.node 49934004120 (.node 49740010320 (.leaf 49721752080) (.leaf 49895205360)) (.node 50116912560 (.leaf 50050400400) (.leaf 50301100080))) (.node 50567717200 (.node 50344454160 (.leaf 50316449040) (.leaf 50515985520)) (.node 50690579940 (.leaf 50570760240) (.leaf 51395424080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 52223130960 (.node 51769483920 (.node 51646692240 (.leaf 51554598480) (.leaf 51679948320)) (.node 51912740880 (.leaf 51835143360) (.leaf 52145533440))) (.node 52976935440 (.node 52378326000 (.leaf 52274862640) (.leaf 52611118560)) (.node 53050837840 (.leaf 53022982320) (.leaf 53176471920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 51447155760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 49584815280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 45743738040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15907491600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54124270200 (.node 53775081360 (.node 53741825280 (.node 53490557120 (.leaf 53367694380) .empty) (.leaf 53745982290)) (.node 53930276400 (.leaf 53912018160) (.leaf 54085471440))) (.node 54502558110 (.node 54307178640 (.leaf 54240666480) (.leaf 54491366160)) (.node 54534720240 (.leaf 54506715120) (.leaf 54706251600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55959750000 (.node 55585690160 (.node 54880846020 (.leaf 54761026320) (.leaf 55271604960)) (.node 55836958320 (.leaf 55637421840) (.leaf 55870214400))) (.node 56413397040 (.node 56103006960 (.leaf 56025409440) (.leaf 56335799520)) (.node 56801384640 (.leaf 56568592080) (.leaf 57083186160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 54757983280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 57965347440 (.node 57557960460 (.node 57366738000 (.node 57253276080 (.leaf 57241103920) .empty) (.leaf 57499762320)) (.node 57932091360 (.leaf 57680823200) (.leaf 57936248370))) (.node 58314536280 (.node 58120542480 (.leaf 58102284240) (.leaf 58275737520)) (.node 58497444720 (.leaf 58430932560) (.leaf 58586127600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 60027224400 (.node 59071112100 (.node 58702523880 (.leaf 58696981200) (.leaf 58896517680)) (.node 59775956240 (.leaf 59461871040) (.leaf 59827687920))) (.node 60526065600 (.node 60215675520 (.leaf 60150016080) (.leaf 60293273040)) (.node 60758858160 (.leaf 60603663120) (.leaf 60991650720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 58681632240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 57213248400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 62122357440 (.node 61618399920 (.node 61443542160 (.node 61431370000 (.leaf 61403514480) .empty) (.leaf 61557004080)) (.node 61748226540 (.leaf 61690028400) (.leaf 61871089280))) (.node 62310808560 (.node 62155613520 (.leaf 62126514450) (.leaf 62292550320)) (.node 62504802360 (.leaf 62466003600) (.leaf 62621198640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63966222320 (.node 63086783760 (.node 62887247280 (.leaf 62871898320) (.leaf 62892789960)) (.node 63652137120 (.leaf 63261378180) (.leaf 63821918160))) (.node 64405941600 (.node 64217490480 (.leaf 64017954000) (.leaf 64340282160)) (.node 64483539120 (.leaf 64417026960) (.leaf 64716331680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62776393680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 65938492620 (.node 65633808240 (.node 65181916800 (.node 64949124240 (.leaf 64793929200) .empty) (.leaf 65621636080)) (.node 65808666000 (.leaf 65747270160) (.leaf 65880294480))) (.node 66695068440 (.node 66345879600 (.leaf 66316780530) (.leaf 66501074640)) (.node 66927861000 (.leaf 66811464720) (.leaf 66966659760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68156488400 (.node 67277049840 (.node 67083056040 (.leaf 67077513360) (.leaf 67121854800)) (.node 67842403200 (.leaf 67716769120) (.leaf 68012184240))) (.node 68596207680 (.node 68407756560 (.leaf 68208220080) (.leaf 68530548240)) (.node 68673805200 (.leaf 68607293040) (.leaf 68906597760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67062164400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64784800080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 61273452240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70070560560 (.node 69811902160 (.node 69372182880 (.node 69139390320 (.leaf 68984195280) .empty) (.leaf 69750470790)) (.node 69937536240 (.leaf 69824074320) (.leaf 69998932080))) (.node 70691340720 (.node 70507046610 (.leaf 70128758700) (.leaf 70560650160)) (.node 71001730800 (.leaf 70885334520) (.leaf 71156925840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72346754480 (.node 71467315920 (.node 71273322120 (.leaf 71267779440) (.leaf 71312120880)) (.node 72032669280 (.leaf 71907035200) (.leaf 72316324080))) (.node 72786473760 (.node 72598022640 (.leaf 72398486160) (.leaf 72720814320)) (.node 73096863840 (.leaf 72797559120) (.leaf 73165332240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 71252430480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74829875120 (.node 74127802320 (.node 73940736870 (.node 73562448960 (.leaf 73329656400) .empty) (.leaf 74002168240)) (.node 74319024780 (.leaf 74189198160) (.leaf 74750916240))) (.node 75347191920 (.node 75075600600 (.leaf 74881606800) (.leaf 75191996880)) (.node 75502386960 (.leaf 75463588200) (.leaf 75657582000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76996139220 (.node 76588752240 (.node 76506590160 (.leaf 76222935360) (.leaf 76537020560)) (.node 76911080400 (.leaf 76788288720) (.leaf 76987825200))) (.node 77312995760 (.node 77287129920 (.leaf 77187361680) (.leaf 77299382160)) (.node 77364727440 (.leaf 77355598320) (.leaf 77519922480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 76097301280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 73174461360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 79020141200 (.node 78318068400 (.node 78140702640 (.node 78131002950 (.leaf 77985507600) .empty) (.leaf 78192434320)) (.node 78509290860 (.leaf 78379464240) (.leaf 78916677840))) (.node 79537458000 (.node 79265866680 (.leaf 79071872880) (.leaf 79382262960)) (.node 79692653040 (.leaf 79653854280) (.leaf 79731451800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 81178091280 (.node 80696856240 (.node 80313433200 (.leaf 80041841880) (.leaf 80413201440)) (.node 80779018320 (.leaf 80727286640) (.leaf 81101346480))) (.node 81477396000 (.node 81316231920 (.leaf 81186405300) (.leaf 81377627760)) (.node 81503261840 (.leaf 81489648240) (.leaf 81554993520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79847848080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82699556940 (.node 82330968720 (.node 82175773680 (.leaf 81942981120) (.leaf 82321269030)) (.node 82508334480 (.leaf 82382700400) (.leaf 82569730320))) (.node 83456132760 (.node 83106943920 (.leaf 82707870960) (.leaf 83210407280)) (.node 83844120360 (.leaf 83572529040) (.leaf 83882919120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85376671380 (.node 84620095560 (.node 84232107960 (.leaf 84193309200) (.leaf 84503699280)) (.node 84969284400 (.leaf 84887122320) (.leaf 85368357360))) (.node 85745259600 (.node 85567893840 (.leaf 85506498000) (.leaf 85693527920)) (.node 85900454640 (.leaf 85754959290) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 84038114160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81710188560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77752715040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 68975066160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 53309496240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 9 27469522080) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 22115293200 =
      [0, 0, 6052606560, 6052606560, 15364308960, 15364308960, 42833831040, 42833831040, 47955267360, 47955267360, 73096863840, 73096863840, 75424789440, 75424789440, 81477396000, 93117024000, 93117024000, 103825481760, 103825481760, 126639152640, 126639152640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 9 22115293200 = 27469522080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 9 20 phases = true := by
  decide +kernel

theorem exactSample_55_9 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((27469522080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 9 (by decide) 27469522080 22115293200 phases ?_ phasesBound witnessGap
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
