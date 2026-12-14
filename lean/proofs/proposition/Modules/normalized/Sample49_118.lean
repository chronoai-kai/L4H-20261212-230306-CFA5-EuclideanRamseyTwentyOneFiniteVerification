import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 814773960 (.node 407386980 (.node 358142400 (.node 232792560 (.leaf 191711520) .empty) (.leaf 392071680)) (.node 698377680 (.leaf 465585120) (.leaf 761866560))) (.node 1451530080 (.node 1163962800 (.leaf 1086365280) (.leaf 1396755360)) (.node 1862340480 (.leaf 1658646990) (.leaf 1914072160))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2650253760 (.node 2256297120 (.node 2017535520 (.leaf 1965803840) (.leaf 2095133040)) (.node 2502520020 (.leaf 2327925600) (.leaf 2560718160))) (.node 2909907000 (.node 2751184800 (.leaf 2711348640) (.leaf 2793510720)) (.node 3259095840 (.leaf 3065102040) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4548408480 (.node 4154451840 (.node 3851658720 (.leaf 3841077240) (.leaf 4035071040)) (.node 4423058640 (.leaf 4190266080) (.leaf 4500656160))) (.node 5005040040 (.node 4655851200 (.leaf 4597653060) (.leaf 4952132640)) (.node 5276631360 (.leaf 5160235080) (.leaf 5354228880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6181935760 (.node 6052606560 (.node 5641796160 (.leaf 5587021440) (.leaf 5840976960)) (.node 6130204080 (.leaf 6104338240) (.leaf 6156069920))) (.node 6395669280 (.node 6259533280 (.leaf 6207801600) (.leaf 6285399120)) (.node 6518191680 (.leaf 6446563200) (.leaf 6692786100))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5489003520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3753780030 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8041924800 (.node 7100173080 (.node 6941450880 (.node 6901614720 (.leaf 6840519840) .empty) (.leaf 6983776800)) (.node 7449361920 (.leaf 7255368120) (.leaf 7914947040))) (.node 8380532160 (.node 8225337120 (.leaf 8161433280) (.leaf 8277068800)) (.node 8690922240 (.leaf 8613324720) (.leaf 8738674560))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9631792170 (.node 9195306120 (.node 8930769120 (.leaf 8846117280) (.leaf 9132631200)) (.node 9421251840 (.leaf 9350501160) (.leaf 9544494960))) (.node 10294604320 (.node 10031243040 (.leaf 9777287520) (.leaf 10242872640)) (.node 10346336000 (.leaf 10320470160) (.leaf 10372201840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8787919140 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11174042880 (.node 10883052180 (.node 10475665200 (.leaf 10449799360) (.leaf 10708457760)) (.node 11030785920 (.leaf 10941250320) (.leaf 11131716960))) (.node 11639628000 (.node 11445634200 (.leaf 11424742560) (.leaf 11492601120)) (.node 12105213120 (.leaf 11726925210) (.leaf 12232190880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12978185220 (.node 12570798240 (.node 12415603200 (.leaf 12399266880) (.leaf 12519066560)) (.node 12881188320 (.leaf 12803590800) (.leaf 12928940640))) (.node 13501968480 (.node 13121035200 (.leaf 13036383360) (.leaf 13322897280)) (.node 13611517920 (.leaf 13540767240) (.leaf 13734761040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12351699360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10398067680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6750984240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14665931280 (.node 14536602080 (.node 14221509120 (.node 13967553600 (.leaf 13822058250) .empty) (.leaf 14510736240)) (.node 14614199600 (.leaf 14588333760) (.leaf 14640065440))) (.node 14898723840 (.node 14743528800 (.leaf 14691797120) (.leaf 14871336480)) (.node 15221052000 (.leaf 15073318260) (.leaf 15247912680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16295479200 (.node 15829894080 (.node 15615008640 (.leaf 15364308960) (.leaf 15635900280)) (.node 16131155040 (.leaf 15917191290) (.leaf 16210827360))) (.node 16993856880 (.node 16709332640 (.leaf 16605869280) (.leaf 16761064320)) (.node 17226649440 (.leaf 17168451300) (.leaf 17311301280))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15321983040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18157819680 (.node 17907120000 (.node 17692234560 (.leaf 17513163360) (.leaf 17731033320)) (.node 18002624640 (.leaf 17925027120) (.leaf 18012324330))) (.node 18830331520 (.node 18411775200 (.leaf 18402864480) (.leaf 18778599840)) (.node 18882063200 (.leaf 18856197360) (.leaf 18933794880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20020160160 (.node 19554575040 (.node 19263584340 (.leaf 19088989920) (.leaf 19300619520)) (.node 19805274720 (.leaf 19709770080) (.leaf 19826166360))) (.node 20485745280 (.node 20321421120 (.leaf 20199231360) (.leaf 20401093440)) (.node 41938475040 (.leaf 20951330400) (.leaf 42057855840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19061602560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17496198720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 43299416160 (.node 42523440960 (.node 42368245920 (.leaf 42339146850) (.leaf 42417254880)) (.node 42970767840 (.leaf 42833831040) (.leaf 43183019880))) (.node 43765001280 (.node 43532208720 (.leaf 43341742080) (.leaf 43590406860)) (.node 44075391360 (.leaf 43836629760) (.leaf 44127123040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 45006561600 (.node 44282318080 (.node 44204720560 (.leaf 44178854720) (.leaf 44230586400)) (.node 44434279890 (.leaf 44308183920) (.leaf 44696171520))) (.node 45394549200 (.node 45278152920 (.leaf 45161756640) (.leaf 45331060320)) (.node 45860134320 (.leaf 45685539900) (.leaf 45901215360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 44152988880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 46558512000 (.node 46403316960 (.node 46248121920 (.leaf 46128741120) (.leaf 46299853600)) (.node 46522697760 (.leaf 46431534240) (.leaf 46529412930))) (.node 47256889680 (.node 46791304560 (.leaf 46713707040) (.leaf 47161033920)) (.node 47373285960 (.leaf 47320378560) (.leaf 47489682240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 48394986640 (.node 48265657440 (.node 47955267360 (.leaf 47780672940) (.leaf 48026895840)) (.node 48343254960 (.leaf 48317389120) (.leaf 48369120800))) (.node 48886437600 (.node 48472584160 (.leaf 48420852480) (.leaf 48498450000)) (.node 49468419000 (.leaf 49352022720) (.leaf 49521326400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 47514186720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 46092926880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 42241268160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13812358560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 50593583040 (.node 50319007200 (.node 50127997920 (.node 50050400400 (.leaf 49680671040) .empty) (.leaf 50283192960)) (.node 50438388000 (.leaf 50410170720) (.leaf 50541851360))) (.node 50981570640 (.node 50748778080 (.leaf 50712963840) (.leaf 50903973120)) (.node 51447155760 (.leaf 51156165060) (.leaf 51510644640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 52636984400 (.node 52407425070 (.node 51835143360 (.leaf 51679948320) (.leaf 52145533440)) (.node 52559386880 (.leaf 52533521040) (.leaf 52611118560))) (.node 52766313600 (.node 52688716080 (.leaf 52662850240) (.leaf 52714581920)) (.node 53076703680 (.leaf 53005075200) (.leaf 53251298100))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 51563552040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54473459040 (.node 53870937120 (.node 53658685080 (.leaf 53542288800) (.leaf 53711592480)) (.node 54318264000 (.leaf 54240666480) (.leaf 54424450080))) (.node 54732117440 (.node 54600436800 (.leaf 54502558110) (.leaf 54628654080)) (.node 54903229920 (.leaf 54783849120) (.leaf 54939044160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 56025409440 (.node 55404629280 (.node 55297186560 (.leaf 55171836720) (.leaf 55346431140)) (.node 55700910720 (.leaf 55637421840) (.leaf 55753818120))) (.node 56597691150 (.node 56335799520 (.leaf 56103006960) (.leaf 56390574240)) (.node 56853116320 (.leaf 56801384640) (.leaf 56878982160))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 55130755680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 53517784320 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 58198140000 (.node 57499762320 (.node 57266969760 (.node 57195341280 (.leaf 56956579680) .empty) (.leaf 57441564180)) (.node 57732554880 (.leaf 57690228960) (.leaf 57848951160))) (.node 58790702880 (.node 58663725120 (.leaf 58508530080) (.leaf 58692824190)) (.node 59093496000 (.leaf 58974115200) (.leaf 59129310240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59891176800 (.node 59521381920 (.node 59439700320 (.leaf 59362102800) (.leaf 59487452640)) (.node 59594895360 (.leaf 59536697220) (.leaf 59827687920))) (.node 60293273040 (.node 60099279240 (.leaf 59944084200) (.leaf 60215675520)) (.node 60526065600 (.leaf 60428047680) (.leaf 60580840320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 59321021760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61224443280 (.node 61043382400 (.node 60875254440 (.leaf 60787957230) (.leaf 60991650720)) (.node 61095114080 (.leaf 61069248240) (.leaf 61146845760))) (.node 61690028400 (.node 61457235840 (.leaf 61385607360) (.leaf 61631830260)) (.node 61840658880 (.leaf 61779564000) (.leaf 61880495040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63216112960 (.node 62853991200 (.node 62194412280 (.leaf 62039217240) (.leaf 62388406080)) (.node 63100477440 (.leaf 62980968960) (.leaf 63164381280))) (.node 63677718720 (.node 63552368880 (.leaf 63319576320) (.leaf 63629966400)) (.node 63785161440 (.leaf 63726963300) (.leaf 64071675360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61922820960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 60780021120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 56904848000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65285380160 (.node 64970287200 (.node 64483539120 (.node 64289545320 (.leaf 64134350280) .empty) (.leaf 64716331680)) (.node 65233648480 (.leaf 65181916800) (.leaf 65259514320))) (.node 65414709360 (.node 65337111840 (.leaf 65311246000) (.leaf 65388843520)) (.node 65575873440 (.leaf 65524979520) (.leaf 65647501920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 66431645280 (.node 66070761120 (.node 65969830080 (.leaf 65880294480) (.leaf 66030924960)) (.node 66229483320 (.leaf 66113087040) (.leaf 66384678360))) (.node 67171235040 (.node 66665969370 (.leaf 66578672160) (.leaf 67044257280)) (.node 67354647360 (.leaf 67290743520) (.leaf 67406379040))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 65822096340 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 68441012640 (.node 67917229380 (.node 67820232480 (.leaf 67742634960) (.leaf 67867984800)) (.node 68060079360 (.leaf 67975427520) (.leaf 68261941440))) (.node 68761102410 (.node 68550562080 (.leaf 68479811400) (.leaf 68673805200)) (.node 69160553280 (.leaf 68906597760) (.leaf 69372182880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 69810380640 (.node 69579109600 (.node 69527377920 (.leaf 69475646240) (.leaf 69553243760)) (.node 69630841280 (.leaf 69604975440) (.leaf 69682572960))) (.node 70261027200 (.node 70012362420 (.leaf 69837768000) (.leaf 70160096160)) (.node 70554052800 (.leaf 70303353120) (.leaf 70574944440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 69449780400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 67509842400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 71932901040 (.node 71528577120 (.node 71149871520 (.leaf 70856235450) (.leaf 71234523360)) (.node 71648376800 (.leaf 71544913440) (.leaf 71700108480))) (.node 72282089880 (.node 72165693600 (.leaf 72107495460) (.leaf 72250345440)) (.node 72452207520 (.leaf 72435242880) (.leaf 72631278720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 73640046480 (.node 72941668800 (.node 72846164160 (.leaf 72740828160) (.leaf 72864071280)) (.node 73096863840 (.leaf 72951368490) (.leaf 73350819360))) (.node 73769375680 (.node 73717644000 (.leaf 73665912320) (.leaf 73743509840)) (.node 73821107360 (.leaf 73795241520) (.leaf 73872839040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 72670077480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 74765210520 (.node 74451293280 (.node 74202628500 (.leaf 74028034080) (.leaf 74350362240)) (.node 74648814240 (.leaf 74493619200) (.leaf 74744318880))) (.node 75340137600 (.node 75046501530 (.leaf 74959204320) (.leaf 75260465280)) (.node 75890374560 (.leaf 75424789440) (.leaf 76123167120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 77054337360 (.node 76642473600 (.node 76440611520 (.leaf 76355959680) (.leaf 76520283840)) (.node 76860343560 (.leaf 76821544800) (.leaf 77036430240))) (.node 77541085440 (.node 77287129920 (.leaf 77131934880) (.leaf 77532174720)) (.node 77959641760 (.leaf 77907910080) (.leaf 77985507600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 76297761540 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74000646720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 70768938240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64081442880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 49584815280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 118 27702314640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (118 * (maximumGapScale / 10) : ℕ) 72864071280 =
      [0, 13734761040, 14898723840, 26771144400, 54473459040, 54473459040, 56801384640, 60526065600, 62155613520, 67509842400, 74959204320, 83106943920, 84969284400, 86598832320, 89625135600, 95212157040, 97772875200, 102428726400, 104523859440, 105920614800, 113835561840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 118 72864071280 = 27702314640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 118 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 118 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 118 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 118 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 118 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 118 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 118 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 118 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 118 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 118 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 118 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 118 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 118 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 118 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 118 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 118 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 118 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 118 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 118 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 118 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 118 20 phases = true := by
  decide +kernel

theorem exactSample_49_118 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((118 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 118 (by decide) 27702314640 72864071280 phases ?_ phasesBound witnessGap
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
