# DenseInLarge: mathematical draft, 15 November 2026

Status: mathematical argument below; Lean formalization is separate and must not be inferred from this document. All constructions use robot counts, but fairness is for individual robots. A repeated count pattern is used only together with the explicit service argument below. No claim is made that the theorem is false.

## Conventions and service

Write a configuration on consecutive integer nodes, then reduce modulo n. Start with one robot at each of 0,...,k-1. All paths below stay in [0,k-1]; node k is unvisited because k<n. The sole use of n is this embedding; n<2k is unnecessary for this construction.

For a view (a,b,c), either orientation is available independently to each activated robot. Thus an inward move at a left end tower of size b, with a singleton to its right, is available when R(0,b,1)=some true or R(1,b,0)=some false. Call this B(b). An outward move is available when R(0,b,1)=some false or R(1,b,0)=some true; call it A(b). Reflection gives the corresponding moves at the right end. If neither B(b) nor A(b) holds, both readings are none and every robot at that end can be activated and stay.

For b>=2, write G(b) for an inward-neighbor singleton moving towards the tower: R(b,1,1)=some false or R(1,1,b)=some true. Write D(b) for that singleton moving away from the tower: R(b,1,1)=some true or R(1,1,b)=some false. If neither holds, both readings are none. An isolated tower of mass b is stationary if R(0,b,0)=none; otherwise the scheduler can move any selected subset one step in either direction.

Count patterns below stand for classes of labeled configurations with those counts. If a move takes a proper subset of a tower, choose that subset to contain any robot that needs service. If a cycle leaves some tower robots in place, repeat the same count cycle with a different choice. Robots whose positions remain singleton interior nodes can be served during a phase where their view is (1,1,1), using hM. Whenever a stationary isolated tower is mentioned, activate all its robots at that phase. These choices give exactly the per-robot finite service segments required by FairRuns.exists_fair_run; returning to the same count pattern is enough because its class includes every labeling. This is not an appeal to the paper's unrestricted replay principle.

One additional operation is needed for already peeled towers. Equal-sized isolated towers on the left, separated by at least one empty node, may all move one step left simultaneously and then all move one step right. Counts and every label return to their original positions. Each intermediate tower is still isolated: mutual distances are preserved and the distance from the central block increases. There is an empty node beyond the leftmost tower and a second empty neighbor there. The first tower was formed at least one node inside the original interval, so this excursion stays in the original interval. The reflected operation works on the right. If the innermost tower is adjacent to a singleton, leave it in place (it has view (0,x,1) and can stay in the case where this operation is used), and bounce only the outer prefix. The distance from that fixed innermost tower increases. This services every robot of the moving prefix. In the G case successive peeled towers are at distance x+1>=3; in the D case their distance is x>=2. Therefore the whole-prefix operation, rather than independent bounces, is essential in the D case when x=2.

A stationary central configuration together with stationary peeled towers is a freeze before node k is visited. If a peeled tower group moves, its outward-and-back operation makes a recurrent nonconstant configuration while all the other stationary robots are activated. A central nonconstant cycle can be interleaved with the service operations for the peeled groups whenever its central count pattern is restored.

## 1. Compression and the first missing inward rule

Let q=floor((k-1)/2). If B(b) holds for every 1<=b<=q, repeatedly activate all robots of both end towers, moving in. Starting from 1^k, the intermediate patterns are S_b=(b,1^(k-2b),b), on nodes b-1,...,k-b. For even k the last pattern has two adjacent towers of size k/2. For odd k it is one isolated k-tower. Section 2 handles these endings.

Otherwise let x be the least b in [2,q] with not B(b). B(1) follows from hX,hY, and B(b) holds for every 1<=b<x. Reach S_x by those smaller inward rules. If A(x) holds, move x-1 robots from each end tower one step out. This restores the count pattern S_(x-1), and B(x-1) returns to S_x. Any requested robot in an end tower may be among the x-1 outward movers. Every other robot is an interior singleton with view (1,1,1) at S_(x-1), and can be activated there. Thus this is a fair recurrent class with a changing position. This also covers a single central singleton, since its two neighbors at the decompressed phase are singleton nodes.

Hence assume neither B(x) nor A(x). Every end x-tower with a neighboring singleton can stay under both orientations. If S_x has exactly one singleton, use Section 4 below. Otherwise its two inner border singletons have view (x,1,1), reflected on the right. If neither G(x) nor D(x), activate everybody and freeze (other singleton interiors use hM). If G(x) is available choose Section 3G; otherwise D(x) is available and choose Section 3D. The choice remains fixed for every later layer.

## 2. Endings before the first missing rule

These endings also apply to a central residual block; the available inward rules are specified in Section 3. Peeled towers are serviced as above.

A residual block of one singleton is deferred to Section 5 in the G case and Section 4 in the D case. Two neighboring singletons exchange places by B(1), or by D(x) when they have adjacent outer x-towers; this is a count-preserving, nonconstant round serving either singleton.

An odd block of m>=3 compresses to one isolated m-tower using B(1),...,B((m-1)/2). If R(0,m,0)=none, it stays. Otherwise activate m-1 robots, half moving left and half right, leaving one at the center. The resulting pattern is ((m-1)/2,1,(m-1)/2), and B((m-1)/2) returns to the m-tower. Any requested tower robot may be one of the m-1 movers. For m=3 in a D residual, the two outer singleton views are (x,1,1), so D(x), rather than B(1), returns them to the central 3-tower. In every other residual, these views are the advertised B views because the neighboring peeled towers are outside visibility.

An even block of m>=4 compresses to two adjacent towers of size a=m/2. At view (0,a,a), if either orientation permits staying, both towers can stay. Otherwise, if an outward move is available, send a-1 robots from each tower outward. This restores S_(a-1), and B(a-1) returns; when a-1=1 in a D residual, D(x) is the correct return rule at the outer singletons. Any requested tower robot can be selected as a mover. If no outward move is available, an inward move is available; select one robot from each tower and exchange their nodes. Counts are unchanged, positions change, and any requested robot can be selected. Peeled groups can be serviced at the compressed phase, where every peeled tower is isolated.

## 3G. Repeated peeling towards towers

Apply G(x) to both inner border singletons of S_x whenever there are at least two such singletons. Each joins its neighboring x-tower, producing two isolated a-towers with a=x+1. The remaining singleton block loses 2a robots and 2a nodes from its enclosing interval, with one empty node between each new tower and the residual block. Compress the residual block with B(1),...,B(x-1), then repeat if it reaches S_x with at least two inner singletons. This terminates because 2a robots are peeled each time. All peeled towers have mass a and successive left (or right) peeled towers have distance x+1>=3. They are stationary or admit the collective excursions above; do not assume they are disabled.

The terminal residual number m is 0<=m<=2x+1. For m=0, service the peeled towers and freeze or recur as appropriate. For 2<=m<=2x use Section 2; all its inward rules have index <x. For m=2x+1 reach S_x and use Section 4. For m=1 use Section 5. This also describes the situation where there are no earlier peeled layers.

## 3D. Repeated peeling away from towers

Assume G(x) is unavailable and D(x) is available. With at least three inner singletons in S_x, move both border singletons inward by D(x). The two outer x-towers become isolated; the inner robots are exactly the configuration obtained by activating the borders of a fresh block of m-2x singleton robots, using D(x) in place of B(1) for that first round. Thus it is S_2 when m-2x>=4, and one 3-tower when m-2x=3. Thereafter B(2),...,B(x-1) are available for the next compression. Repeat peeling whenever the new S_x has at least three inner singletons. Each layer removes 2x robots. Successive peeled x-towers have distance x>=2. Service their whole outer prefixes together, as in the service paragraph.

The terminal central number m lies in [3,2x+2] (or is the original, smaller block if no peeling occurred). For 3<=m<=2x use Section 2. For m=2x+1 use Section 4. For m=2x+2 there are two central singletons between two x-towers. Activate these two singletons simultaneously by D(x); they exchange positions. The bordering x-towers can be activated and stay because both readings at (0,x,1) are none. All other peeled x-towers are isolated; service their moving outer prefixes or activate them staying. This is a fair nonconstant recurrent class. No forbidden B(x) is used.

## 4. One singleton between adjacent x-towers

Here the central count pattern is (x,1,x), and end towers can stay since B(x),A(x) are unavailable. If R(x,1,x)=none, activate this whole central pattern staying. Other peeled groups are serviced at this phase, yielding a freeze or a nonconstant recurrent class.

Otherwise send the singleton into the left tower; counts become (x+1,0,x). If R(0,x+1,0) moves, send one robot of the (x+1)-tower back to the hole and restore (x,1,x). A requested central robot in either x-tower can be activated staying at the restored phase; the singleton is activated by the merge. Thus the resulting class is fair and changing.

If R(0,x+1,0)=none, the new left tower stays. If there are no earlier peeled towers and R(0,x,0) moves, the right x-tower can bounce one node right and back inside the original interval (x>=2 supplies its outward empty neighbor and its next empty neighbor). With D layers the right tower moves as part of the whole right x-chain; the left outer prefix omits the new, stationary (x+1)-tower. With G layers, earlier a=x+1 towers are stationary by the present assumption; the nearest right outer a-tower is at distance x+1>=3 from the right x-tower, so that x-tower can bounce right one node and back. If R(0,x,0)=none instead, all central towers stay. Activate all the stationary towers while performing any available outer-chain excursion; if none is available, freeze. Every resulting configuration is inside the original interval.

## 5. A lone isolated singleton between G layers

Here a=x+1, the nearest a-towers are at b and b+4, and the singleton is at b+2. Earlier a-towers, if present, are spaced x+1>=3. If R(0,1,0)=none, the singleton stays and the peeled tower groups alone give a freeze or recurrent class.

If R(0,1,0) moves and R(0,a,0) moves, move the whole left group one step left and the whole right group one step right. With these groups parked, the singleton can move between b+2 and b+1: at both nodes its neighbors are empty. Move it out and back, then return the groups. This is a label-preserving fair cycle serving every robot.

Assume R(0,1,0) moves but R(0,a,0)=none. Move the singleton from b+2 to b+1. Inspect the adjacent pair (a,1).

* If the singleton can move away from the tower, it returns to b+2, a nonconstant cycle. All a-towers are activated staying when isolated.
* Otherwise, if the singleton can move towards the tower, merge it, obtaining an isolated (a+1)-tower. If R(0,a+1,0)=none, freeze. If it moves, return one selected robot to b+1 and merge that singleton again. The recurrent class is the isolated (a+1)-tower; any requested robot may be the departing singleton. Other a-towers stay.
* Otherwise both orientations keep the singleton in place. If the a-tower can stay in the pair, freeze. If it can move inward, move all a robots onto the singleton. The isolated (a+1)-tower either stays, or can send a selected a-robot subset back to b. Moving these a robots inward again closes the count cycle; any requested robot may belong to the selected subset.
* In the remaining case the a-tower can move outward. Send a-1=x robots from b to b-1. The local counts become (x,1,1), on b-1,b,b+1. Apply G(x) to the singleton at b, obtaining an isolated a-tower at b-1 and the visitor singleton at b+1. The visitor now bounces between b+1 and b+2 with view (0,1,0) at both nodes. All a-towers stay. The shifted a-tower is still isolated from an earlier layer: its new distance from that earlier tower is x>=2. The next right a-tower is at b+4, two nodes beyond the right endpoint of this singleton bounce.

These possibilities exhaust the two readings for the singleton and the tower. This is the only place the proof uses G(x) a second time after peeling. Every excursion stays in the original interval because b>=x-1>=1.

## Second check of arithmetic, boundary views, and fairness

1. S_x has total mass 2x+(k-2x)=k. A(x) moving x-1 from both ends gives S_(x-1); the singleton immediately inside each old tower has two singleton neighbors at that decompressed phase, including when there is just one central singleton. Tower service uses selection of identities, not an unjustified fixed-label return.
2. G peeling removes exactly 2(x+1) robots; left tower positions differ by x+1 between successive layers. D peeling removes exactly 2x robots; positions differ by x. D residual first-round boundary views are (x,1,1), so using B(1) there would be wrong: the proof explicitly uses D(x). Its residual m=3 collapses directly to 3, and m=2x+2 is a swap, not two new 2-towers.
3. For G residual m=2x+1 the final merge uses the symmetric view (x,1,x), not G(x); for m=1 the symmetric view is (0,1,0). These distinct cases are not silently identified.
4. Group excursions preserve distances >=2, and increase the distance to every fixed central robot. A group prefix omitting a fixed innermost tower moves away from that tower. The leftmost possible base position is x-1>=1, so outward motion remains >=0 and has an empty outside neighbor. The reflected assertion holds at the right end.
5. Every count recurrence supplies service to each requested robot by selecting it as a mover, by activating it under a none rule, or by a peeled group excursion. In a stationary case, if any peeled group must move, use its excursion for nonconstancy. If no group must move and no central cycle is used, all robots can be activated staying. Hence each leaf gives an actual fair recurrence or a freeze with node k unvisited. Applying exists_fair_run or exists_frozen_run proves Defeats n k R.

## Checked defects in the paper's sketch

The arXiv PDF pages 8-11 were extracted and pages 9-11 inspected as rendered PDF images. In particular the text on page 9 really says that both moves in Lemma 3.6 produce local pattern 0x01. For D(x) from 0,x,1,1, the departing singleton joins the next singleton, so the pattern is 0,x,0,2. After a single isolated x-tower robot moves into the hole the pattern is 0,x-1,1,2, not 0,x,1,1. Thus that stated two-step replay does not establish the claimed exclusion of T_sgl(x). This is a defect of that argument, not a counterexample to dense_in_large or to the final impossibility theorem.

Smallest example within the requested range: k=5,n=6. Start positions [0,1,2,3,4]. Activate robot 0 inward to get [1,1,2,3,4]. Activate robot 2 by D(2), to get [1,1,3,3,4]. Its multiplicities are [0,2,0,2,1,0]. If R(0,2,0) moves, send one of the robots at 1 into 2, giving [1,2,3,3,4], with multiplicities [0,1,1,2,1,0]. This does not restore [1,1,2,3,4]. These are direct counts and preserve all five robots. A scratch Lean check records the same transition independently.

The page-10 formulas also omit the parity constraint on the number of symmetrically peeled towers: peeling creates towers in pairs, so the total peeled count is even and need not be floor(k/S). The odd-residual paragraph says a (kappa+1)-tower is created, then discusses a kappa-tower; mass conservation requires kappa. The repaired argument above uses explicit recurrences for residual mass and never uses either formula. The original replay argument also needs the individual-robot service check already identified in FairRuns.lean.
