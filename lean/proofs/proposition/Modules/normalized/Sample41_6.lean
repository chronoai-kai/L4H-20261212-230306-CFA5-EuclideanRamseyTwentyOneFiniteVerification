import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 731633760 (.node 465585120 (.node 258658400 (.node 232792560 (.leaf 35814240) .empty) (.leaf 399072960)) (.node 659578920 (.leaf 565353360) (.leaf 698377680))) (.node 1064194560 (.node 897914160 (.node 808647840 (.leaf 756575820) .empty) (.leaf 931170240)) (.node 1086365280 (.leaf 1074427200) (.leaf 1370889520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1989318240 (.node 1862340480 (.node 1707145440 (.node 1561079520 (.leaf 1533692160) .empty) (.leaf 1790712000)) (.node 1914072160 (.leaf 1891439550) (.leaf 1939938000))) (.node 2327925600 (.node 2269727460 (.leaf 2128389120) (.leaf 2285599680)) (.node 2581881120 (.leaf 2483120640) (.leaf 2829324960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1513151640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3602158560 (.node 3358864080 (.node 3192583680 (.node 3052169120 (.leaf 3026303280) .empty) (.leaf 3259095840)) (.node 3491888400 (.leaf 3453089640) (.leaf 3525144480))) (.node 3879876000 (.node 3857705280 (.leaf 3724680960) (.leaf 3867937920)) (.node 4327202880 (.leaf 4306662360) (.leaf 4354590240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5079110400 (.node 4707582880 (.node 4655851200 (.node 4589339040 (.leaf 4584222720) .empty) (.leaf 4684950270)) (.node 4921899840 (.leaf 4733448720) (.leaf 5063238180))) (.node 5470625160 (.node 5276631360 (.leaf 5121436320) (.leaf 5375391840)) (.node 5671673280 (.leaf 5622835680) (.leaf 5819814000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4500656160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2878162560 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6388862480 (.node 6246600360 (.node 6052606560 (.node 5986094400 (.leaf 5845679840) .empty) (.leaf 6152374800)) (.node 6318655200 (.leaf 6285399120) (.leaf 6339120480))) (.node 7175488320 (.node 7100173080 (.node 6673386720 (.leaf 6518191680) .empty) (.leaf 7148100960)) (.node 7382849760 (.leaf 7377733440) (.leaf 7449361920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8380532160 (.node 7872621120 (.node 7715410560 (.node 7526959440 (.leaf 7501093600) .empty) (.leaf 7856748900)) (.node 8168902560 (.leaf 8070142080) (.leaf 8235036810))) (.node 8613324720 (.node 8447044320 (.leaf 8416346400) (.leaf 8465184000)) (.node 8639190560 (.leaf 8625576960) (.leaf 8779605120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7478460990 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9622092480 (.node 9132631200 (.node 9078909840 (.node 9040111080 (.leaf 8945885520) .empty) (.leaf 9112165920)) (.node 9311702400 (.leaf 9182373200) (.leaf 9466897440))) (.node 9968999040 (.node 9893683800 (.leaf 9725555840) (.leaf 9941611680)) (.node 10176360480 (.leaf 10171244160) (.leaf 10242872640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11240555040 (.node 10962413280 (.node 10855484640 (.node 10666131840 (.leaf 10650259620) .empty) (.leaf 10863652800)) (.node 11174042880 (.leaf 11028547530) (.leaf 11209857120))) (.node 11573115840 (.node 11406835440 (.leaf 11258694720) (.leaf 11554976160)) (.node 11691359680 (.leaf 11639628000) (.leaf 11739396240))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10294604320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8846117280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5832066240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12519066560 (.node 11975883920 (.node 11926141920 (.node 11905676640 (.leaf 11872420560) .empty) (.leaf 11950018080)) (.node 12260408160 (.leaf 12105213120) (.leaf 12415603200))) (.node 12969871200 (.node 12789897120 (.node 12762509760 (.leaf 12687194520) .empty) (.leaf 12964754880)) (.node 13088115040 (.leaf 13036383360) (.leaf 13443770340))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14348486880 (.node 13967553600 (.node 13755924000 (.node 13681039680 (.leaf 13657163520) .empty) (.leaf 13822058250)) (.node 14052205440 (.leaf 14034065760) (.leaf 14200346160))) (.node 14532906960 (.node 14433138720 (.leaf 14366626560) (.leaf 14484870400)) (.node 14665931280 (.leaf 14627132520) (.leaf 14699187360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13648995360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15556020480 (.node 15209113920 (.node 15015120120 (.node 14956921980 (.leaf 14743528800) .empty) (.leaf 15053918880)) (.node 15364308960 (.leaf 15312577280) (.leaf 15480705240))) (.node 15829894080 (.node 15758265600 (.leaf 15583407840) (.leaf 15763381920)) (.node 15881625760 (.leaf 15878903040) (.leaf 15985089120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16845716160 (.node 16567070520 (.node 16474550400 (.node 16450674240 (.leaf 16237281060) .empty) (.leaf 16549434720)) (.node 16761064320 (.leaf 16615568970) (.leaf 16827576480))) (.node 17226649440 (.node 17141997600 (.leaf 16993856880) (.leaf 17160137280)) (.node 17420643240 (.leaf 17278381120) (.leaf 17492698080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16140284160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14719652640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18376918560 (.node 18106088000 (.node 17847429600 (.node 17750432700 (.leaf 17537039520) .empty) (.leaf 18002624640)) (.node 18224331840 (.leaf 18157819680) (.leaf 18274215960))) (.node 18623404800 (.node 18551776320 (.leaf 18404305920) (.leaf 18556892640)) (.node 18675136480 (.leaf 18672413760) (.leaf 18778599840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19639226880 (.node 19360581240 (.node 19268061120 (.node 19244184960 (.leaf 19030791780) .empty) (.leaf 19342945440)) (.node 19554575040 (.leaf 19409079690) (.leaf 19621087200))) (.node 40040320320 (.node 39786364800 (.leaf 19787367600) (.leaf 39885125280)) (.node 40098518460 (.leaf 40082646240) (.leaf 40239856800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18933794880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 40861941120 (.node 40577533920 (.node 40476806370 (.node 40454173760 (.leaf 40428307920) .empty) (.leaf 40505905440)) (.node 40834553760 (.leaf 40661100480) (.leaf 40855094280))) (.node 41281880640 (.node 40995995040 (.leaf 40971490560) (.leaf 40997356400)) (.node 41304051360 (.leaf 41293818720) (.leaf 41437075680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 42135453360 (.node 41802892560 (.node 41636612160 (.node 41611670100 (.leaf 41540539040) .empty) (.leaf 41669868240)) (.node 41969172960 (.leaf 41902660800) (.leaf 42109587520))) (.node 42678636000 (.node 42368245920 (.leaf 42332431680) (.leaf 42579875520)) (.node 42876156960 (.leaf 42833831040) (.leaf 42892029180))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 41470331760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 40378927680 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17513163360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11833621800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 43648605000 (.node 43299416160 (.node 43221818640 (.node 43172438400 (.leaf 43048716480) .empty) (.leaf 43270317090)) (.node 43506342880 (.leaf 43454611200) (.leaf 43628064480))) (.node 43997793840 (.node 43789505760 (.node 43765001280 (.leaf 43655451840) .empty) (.leaf 43790867120)) (.node 44075391360 (.leaf 44026892910) (.leaf 44087329440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44903098240 (.node 44430122880 (.node 44334049760 (.node 44263842480 (.leaf 44230586400) .empty) (.leaf 44405180820)) (.node 44696171520 (.leaf 44463378960) (.leaf 44762683680))) (.node 45373386240 (.node 45125942400 (.leaf 44928964080) (.leaf 45161756640)) (.node 45494317440 (.leaf 45472146720) (.leaf 45627341760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 44097562080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46299853600 (.node 46015329360 (.node 45842227200 (.node 45826878240 (.leaf 45685539900) .empty) (.leaf 45965949120)) (.node 46248121920 (.leaf 46019413440) (.leaf 46262230560))) (.node 46558512000 (.node 46448962560 (.leaf 46442115720) (.leaf 46476349920)) (.node 46820403630 (.leaf 46791304560) (.leaf 46868902080))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 47696608960 (.node 47198691540 (.node 47057353200 (.node 47024097120 (.leaf 46891072800) .empty) (.leaf 47127560480)) (.node 47256889680 (.leaf 47223633600) (.leaf 47489682240))) (.node 48265657440 (.node 47919453120 (.leaf 47800072320) (.leaf 47955267360)) (.node 48382053720 (.leaf 48287828160) (.leaf 48420852480))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 46880840160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45669667680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 49093364320 (.node 48808840080 (.node 48635737920 (.node 48620388960 (.leaf 48479050620) .empty) (.leaf 48759459840)) (.node 49041632640 (.leaf 48812924160) (.leaf 49055741280))) (.node 49584815280 (.node 49269860640 (.node 49242473280 (.leaf 49235626440) .empty) (.leaf 49352022720)) (.node 49662412800 (.leaf 49613914350) (.leaf 49674350880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 50490119680 (.node 50017144320 (.node 49921071200 (.node 49850863920 (.leaf 49817607840) .empty) (.leaf 49992202260)) (.node 50283192960 (.leaf 50050400400) (.leaf 50390635680))) (.node 51059168160 (.node 50748778080 (.leaf 50593583040) (.leaf 51042831840)) (.node 51175564440 (.leaf 51081338880) (.leaf 51214363200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 49684583520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 52311813840 (.node 52029137160 (.node 51602350800 (.node 51552970560 (.leaf 51429248640) .empty) (.leaf 51849252000)) (.node 52090758720 (.leaf 52063371360) (.leaf 52145533440))) (.node 52467861600 (.node 52407425070 (.leaf 52378326000) (.leaf 52455923520)) (.node 52611118560 (.leaf 52478094240) (.leaf 52644374640))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 53836342560 (.node 53193099960 (.node 52843911120 (.node 52810655040 (.leaf 52785712980) .empty) (.leaf 53184146400)) (.node 53387093760 (.leaf 53283630400) (.leaf 53542288800))) (.node 54007873920 (.node 53874849600 (.leaf 53852678880) (.leaf 53969075160)) (.node 54111337280 (.leaf 54050199840) (.leaf 54163068960))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 52714581920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 51256689120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 48463178400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 55171836720 (.node 54856882080 (.node 54642762720 (.node 54395861520 (.leaf 54346481280) .empty) (.leaf 54822647880)) (.node 54939044160 (.leaf 54884269440) (.leaf 55105324560))) (.node 55404629280 (.node 55261372320 (.node 55249434240 (.leaf 55200935790) .empty) (.leaf 55271604960)) (.node 55508092640 (.leaf 55437885360) (.leaf 55579223700))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56762585880 (.node 56180604480 (.node 56066250240 (.node 55977657120 (.leaf 55957511610) .empty) (.leaf 56077141120)) (.node 56646189600 (.leaf 56335799520) (.leaf 56668360320))) (.node 57016270080 (.node 56904848000 (.leaf 56801384640) (.leaf 56956579680)) (.node 57189372240 (.leaf 57139992000) (.leaf 57436273440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55604165760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58372734420 (.node 57965347440 (.node 57732554880 (.node 57705167520 (.leaf 57677780160) .empty) (.leaf 57898835280)) (.node 58198140000 (.leaf 58065115680) (.leaf 58301603360))) (.node 58859760960 (.node 58751022330 (.leaf 58397676480) (.leaf 58771167840)) (.node 58974115200 (.leaf 58870651840) (.leaf 59129310240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 59982882960 (.node 59698358720 (.node 59556096600 (.node 59461871040 (.leaf 59439700320) .empty) (.leaf 59594895360)) (.node 59809780800 (.leaf 59750090400) (.leaf 59933502720))) (.node 60498678240 (.node 60409669320 (.leaf 60229784160) (.leaf 60471290880)) (.node 60692346000 (.leaf 60526065600) (.leaf 60758858160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59413834480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57616158600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61922820960 (.node 61544533050 (.node 61095114080 (.node 61089668640 (.leaf 60991650720) .empty) (.leaf 61166245140)) (.node 61664162560 (.leaf 61564678560) (.leaf 61767625920))) (.node 62388406080 (.node 62255381760 (.leaf 62207345200) (.leaf 62349607320)) (.node 62603291520 (.leaf 62543601120) (.leaf 62679396780))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63319576320 (.node 63023294880 (.node 62776393680 (.node 62750527840 (.leaf 62737594920) .empty) (.leaf 62987015520)) (.node 63203180040 (.leaf 63086783760) (.leaf 63292188960))) (.node 63652137120 (.node 63552368880 (.leaf 63485856720) (.leaf 63615857760)) (.node 63862758960 (.leaf 63785161440) (.leaf 63883179360))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62727013440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 65337111840 (.node 64716331680 (.node 64338043770 (.node 64289545320 (.leaf 63959755860) .empty) (.leaf 64358189280)) (.node 65074474080 (.leaf 65000855920) (.leaf 65143118040))) (.node 65647501920 (.node 65544038560 (.leaf 65472907500) (.leaf 65569904400)) (.node 65816805600 (.leaf 65780526240) (.leaf 65880294480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66656269680 (.node 66345879600 (.node 66113087040 (.node 66085699680 (.leaf 65996690760) .empty) (.leaf 66279367440)) (.node 66445647840 (.leaf 66409368480) (.leaf 66578672160))) (.node 67083056040 (.node 66753266580 (.leaf 66682135520) (.leaf 66889062240)) (.node 67151700000 (.leaf 67131554490) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65946806640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63888624800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60858626400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 54222759360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 43033367520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 6 21882500640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 21882500640, 21882500640, 23512048560, 23512048560, 38643564960, 38643564960, 44230586400, 50283192960, 50283192960, 57034177200, 57034177200, 74260826640, 74260826640, 79382262960, 79382262960, 89392343040, 89392343040, 90556305840, 90556305840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 6 19787367600 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 6 20 phases = true := by
  decide +kernel

theorem exactSample_41_6 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 6 (by decide) 21882500640 19787367600 phases ?_ phasesBound witnessGap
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
