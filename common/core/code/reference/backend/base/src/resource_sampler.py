"""Sample process-tree RSS; shared mapped pages may be counted more than once."""
import threading,time,resource

class ResourceSampler:
    def __init__(self,interval=.25):
        self.interval=interval;self.peak=0;self.samples=0;self.stop_event=threading.Event();self.available=False
        try:
            import psutil
            self.psutil=psutil;self.process=psutil.Process();self.available=True
        except ImportError:return
        self.thread=threading.Thread(target=self.sample,daemon=True);self.thread.start()
    def sample(self):
        while not self.stop_event.is_set():
            total=0
            try:processes=[self.process]+self.process.children(recursive=True)
            except self.psutil.Error:processes=[]
            for p in processes:
                try:total+=p.memory_info().rss
                except self.psutil.Error:pass
            self.peak=max(self.peak,total);self.samples+=1;self.stop_event.wait(self.interval)
    def snapshot(self):
        own=resource.getrusage(resource.RUSAGE_SELF);children=resource.getrusage(resource.RUSAGE_CHILDREN)
        return dict(peak_sampled_process_tree_rss_bytes=self.peak if self.available else None,
                    rss_samples=self.samples,rss_sampling_interval_seconds=self.interval,
                    rss_scope='Sum of live process RSS; shared pages can be counted repeatedly',
                    parent_cpu_seconds=own.ru_utime+own.ru_stime,
                    reaped_children_cpu_seconds=children.ru_utime+children.ru_stime)
    def stop(self):
        self.stop_event.set()
        if self.available:self.thread.join()
        return self.snapshot()
